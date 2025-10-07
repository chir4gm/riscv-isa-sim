// See LICENSE for license details.

#include "config.h"
#include "processor.h"
#include "mmu.h"
#include "disasm.h"
#include "decode_macros.h"
#include <cassert>

static void commit_log_reset(processor_t* p)
{
  p->get_state()->log_reg_write.clear();
  p->get_state()->log_mem_read.clear();
  p->get_state()->log_mem_write.clear();
}

static void commit_log_stash_privilege(processor_t* p)
{
  state_t* state = p->get_state();
  state->last_inst_priv = state->prv;
  state->last_inst_xlen = p->get_xlen();
  state->last_inst_flen = p->get_flen();
}

static void commit_log_print_value(FILE *log_file, int width, const void *data)
{
  assert(log_file);

  switch (width) {
    case 8:
      fprintf(log_file, "0x%02" PRIx8, *(const uint8_t *)data);
      break;
    case 16:
      fprintf(log_file, "0x%04" PRIx16, *(const uint16_t *)data);
      break;
    case 32:
      fprintf(log_file, "0x%08" PRIx32, *(const uint32_t *)data);
      break;
    case 64:
      fprintf(log_file, "0x%016" PRIx64, *(const uint64_t *)data);
      break;
    default:
      if (width % 8 == 0) {
        const uint8_t *arr = (const uint8_t *)data;

        fprintf(log_file, "0x");
        for (int idx = width / 8 - 1; idx >= 0; --idx) {
          fprintf(log_file, "%02" PRIx8, arr[idx]);
        }
      } else {
        abort();
      }
      break;
  }
}

static void commit_log_print_value(FILE *log_file, int width, uint64_t val)
{
  commit_log_print_value(log_file, width, &val);
}


struct rvfi_signals_t {
  reg_t order;
  reg_t pc_rdata;
  reg_t pc_wdata;
  reg_t insn;
  reg_t rs1_addr;
  reg_t rs2_addr;
  reg_t rs1_v;
  reg_t rs2_v;
  reg_t rd_addr;
  reg_t rd_v;
  reg_t is_scalar;
  std::string disasm;
  bool valid;
};

static rvfi_signals_t g_rvfi = {0};
// Function to capture RVFI signals before instruction execution
static void capture_rvfi_pre_execution(processor_t* p, reg_t pc, insn_t insn)
{
  // Update order counter
  g_rvfi.order++;
  
  // Set PC rdata (current PC)
  g_rvfi.pc_rdata = pc;
  
  // Set instruction
  g_rvfi.insn = insn.bits();
  
  // Capture disassembly
  g_rvfi.disasm = p->get_disassembler()->disassemble(insn);
  
  // Initialize source registers
  g_rvfi.rs1_addr = 0;
  g_rvfi.rs2_addr = 0;
  g_rvfi.rs1_v = 0;
  g_rvfi.rs2_v = 0;
  
  // Check if this is a vector instruction by looking at the opcode
  bool is_vector_insn = false;
  if (insn.length() == 4) {
    uint32_t opcode = insn.bits() & 0x7F;
    is_vector_insn = (opcode == 0x57); // V-extension opcode
  }
  
  // Extract and capture source register addresses and values
  if (insn.length() == 4) { // 32-bit instruction
    uint32_t inst_bits = insn.bits();
    
    // Extract rs1 and rs2 addresses (standard RISC-V encoding)
    g_rvfi.rs1_addr = (inst_bits >> 15) & 0x1f; // bits 19:15
    g_rvfi.rs2_addr = (inst_bits >> 20) & 0x1f; // bits 24:20
    
    // Capture rs1 and rs2 values BEFORE execution
    if (is_vector_insn) {
      // For vector instructions, read from vector registers
      try {
        g_rvfi.rs1_v = (g_rvfi.rs1_addr != 0) ? p->VU.elt<uint64_t>(g_rvfi.rs1_addr, 0) : 0;
        g_rvfi.rs2_v = (g_rvfi.rs2_addr != 0) ? p->VU.elt<uint64_t>(g_rvfi.rs2_addr, 0) : 0;
      } catch (...) {
        g_rvfi.rs1_v = 0;
        g_rvfi.rs2_v = 0;
      }
    } else {
      // For scalar instructions, read from integer registers
      g_rvfi.rs1_v = (g_rvfi.rs1_addr != 0) ? p->get_state()->XPR[g_rvfi.rs1_addr] : 0;
      g_rvfi.rs2_v = (g_rvfi.rs2_addr != 0) ? p->get_state()->XPR[g_rvfi.rs2_addr] : 0;
    }
    
  } else if (insn.length() == 2) { // 16-bit compressed instruction
    uint16_t inst_bits = insn.bits() & 0xFFFF;
    uint16_t opcode = inst_bits & 0x3;
    uint16_t funct3 = (inst_bits >> 13) & 0x7;
    
    // Compressed instructions are always scalar (no vector compressed instructions)
    switch (opcode) {
      case 0x0: // C0 - Quadrant 0
        switch (funct3) {
          case 0x0: // C.ADDI4SPN
            g_rvfi.rs1_addr = 2; // sp
            break;
          case 0x2: // C.LW
          case 0x3: // C.FLW/C.LD
          case 0x6: // C.SW
          case 0x7: // C.FSW/C.SD
            g_rvfi.rs1_addr = 8 + ((inst_bits >> 7) & 0x7); // rs1' = 8 + bits[9:7]
            if (funct3 == 0x6 || funct3 == 0x7) { // Store instructions
              g_rvfi.rs2_addr = 8 + ((inst_bits >> 2) & 0x7); // rs2' = 8 + bits[4:2]
            }
            break;
        }
        break;
        
      case 0x1: // C1 - Quadrant 1
        switch (funct3) {
          case 0x0: // C.ADDI/C.NOP
          case 0x1: // C.JAL/C.ADDIW
          case 0x2: // C.LI
          case 0x3: // C.ADDI16SP/C.LUI
            g_rvfi.rs1_addr = (inst_bits >> 7) & 0x1f; // rd/rs1
            break;
          case 0x4: // C.SRLI/C.SRAI/C.ANDI/C.SUB/C.XOR/C.OR/C.AND
            g_rvfi.rs1_addr = 8 + ((inst_bits >> 7) & 0x7); // rs1' = 8 + bits[9:7]
            if (((inst_bits >> 10) & 0x3) == 0x3) { // C.SUB/C.XOR/C.OR/C.AND
              g_rvfi.rs2_addr = 8 + ((inst_bits >> 2) & 0x7); // rs2' = 8 + bits[4:2]
            }
            break;
          case 0x5: // C.J
            // No source registers
            break;
          case 0x6: // C.BEQZ
          case 0x7: // C.BNEZ
            g_rvfi.rs1_addr = 8 + ((inst_bits >> 7) & 0x7); // rs1' = 8 + bits[9:7]
            break;
        }
        break;
        
      case 0x2: // C2 - Quadrant 2
        switch (funct3) {
          case 0x0: // C.SLLI
          case 0x4: // C.JR/C.MV/C.EBREAK/C.JALR/C.ADD
            g_rvfi.rs1_addr = (inst_bits >> 7) & 0x1f; // rs1/rd
            if (((inst_bits >> 12) & 0x1) == 0x1 || (inst_bits & 0x7F) != 0) { // C.ADD or C.MV
              g_rvfi.rs2_addr = (inst_bits >> 2) & 0x1f; // rs2
            }
            break;
          case 0x2: // C.LWSP
          case 0x3: // C.FLWSP/C.LDSP
            g_rvfi.rs1_addr = 2; // sp
            break;
          case 0x6: // C.SWSP
          case 0x7: // C.FSWSP/C.SDSP
            g_rvfi.rs1_addr = 2; // sp
            g_rvfi.rs2_addr = (inst_bits >> 2) & 0x1f; // rs2
            break;
        }
        break;
    }
    
    // Compressed instructions always use integer registers
    g_rvfi.rs1_v = (g_rvfi.rs1_addr != 0) ? p->get_state()->XPR[g_rvfi.rs1_addr] : 0;
    g_rvfi.rs2_v = (g_rvfi.rs2_addr != 0) ? p->get_state()->XPR[g_rvfi.rs2_addr] : 0;
  }
  
  // Initialize destination register (will be updated after execution)
  g_rvfi.rd_addr = 0;
  g_rvfi.rd_v = 0;
  g_rvfi.is_scalar = is_vector_insn ? 0 : 1; // Set based on instruction type
}

// Function to update destination register info after instruction execution (RV32IMC + Zve64x focused)
static void update_rvfi_post_execution(processor_t* p)
{
  auto& reg_writes = p->get_state()->log_reg_write;
  
  // Process register writes to get destination register info
  for (auto item : reg_writes) {
    if (item.first == 0)
      continue;

    int rd = item.first >> 4;
    int reg_type = item.first & 0xf;
    
    switch (reg_type) {
    case 0: // Integer register (RV32I base)
      g_rvfi.rd_addr = rd;
      // Read directly from integer register file
      g_rvfi.rd_v = (rd != 0) ? p->get_state()->XPR[rd] : 0;
//      g_rvfi.is_scalar = 1;
      break;
      
    case 2: // Vector register (Zve64x extension)
      g_rvfi.rd_addr = rd;
      g_rvfi.rd_v = p->VU.elt<uint64_t>(rd, 0);
      // Just get the first 64-bit element from the vector register
      // try {
      // g_rvfi.rd_v = p->VU.elt<uint64_t>(rd, 0);
      // } catch (...) {
      //   g_rvfi.rd_v = 0;
      // }
 //     g_rvfi.is_scalar = 0;
      break;
      
    case 4: // CSR (Control and Status Registers)
      g_rvfi.rd_addr = rd;
      // Read CSR value directly from processor state
      try {
        g_rvfi.rd_v = p->get_csr(rd);
      } catch (...) {
        g_rvfi.rd_v = 0;
      }
  //    g_rvfi.is_scalar = 1;
      break;
      
    case 1: // Floating point - not present in RV32IMC
    case 3: // Vector control operations - not interested for now
    default:
      // Skip these register types
      break;
    }
  }
  
  g_rvfi.valid = true;
}

// Function to output RVFI signals
static void output_rvfi_signals(FILE* log_file)
{
  if (!g_rvfi.valid) return;
  
  fprintf(log_file, "RVFI: order=0x%016" PRIx64 
                   " pc_rdata=0x%08" PRIx64 
                   " pc_wdata=0x%08" PRIx64 
                   " insn=0x%08" PRIx64 
                   " rs1_addr=0x%08" PRIx64 
                   " rs2_addr=0x%08" PRIx64 
                   " rs1_v=0x%016" PRIx64 
                   " rs2_v=0x%016" PRIx64 
                   " rd_addr=0x%08" PRIx64 
                   " rd_v=0x%016" PRIx64 
                   " is_scalar=0x%08" PRIx64 
                   " disasm=\"%s\"\n",
          g_rvfi.order, g_rvfi.pc_rdata, g_rvfi.pc_wdata, g_rvfi.insn,
          g_rvfi.rs1_addr, g_rvfi.rs2_addr, g_rvfi.rs1_v, g_rvfi.rs2_v,
          g_rvfi.rd_addr, g_rvfi.rd_v, g_rvfi.is_scalar, g_rvfi.disasm.c_str());
  
  g_rvfi.valid = false;
}
static void commit_log_print_insn(processor_t *p, reg_t pc, insn_t insn)
{
  FILE *log_file = p->get_log_file();

  auto& reg = p->get_state()->log_reg_write;
  auto& load = p->get_state()->log_mem_read;
  auto& store = p->get_state()->log_mem_write;
  int priv = p->get_state()->last_inst_priv;
  int xlen = p->get_state()->last_inst_xlen;
  int flen = p->get_state()->last_inst_flen;

  // print core id on all lines so it is easy to grep
  // fprintf(log_file, "core%4" PRId32 ": ", p->get_id());

  // fprintf(log_file, "%1d ", priv);
  // commit_log_print_value(log_file, xlen, pc);
  // fprintf(log_file, " (");
  // commit_log_print_value(log_file, insn.length() * 8, insn.bits());
  // fprintf(log_file, ")");
  bool show_vec = false;

  for (auto item : reg) {
    if (item.first == 0)
      continue;

    char prefix = ' ';
    int size;
    int rd = item.first >> 4;
    bool is_vec = false;
    bool is_vreg = false;
    switch (item.first & 0xf) {
    case 0:
      size = xlen;
      prefix = 'x';
      break;
    case 1:
      size = flen;
      prefix = 'f';
      break;
    case 2:
      size = p->VU.VLEN;
      prefix = 'v';
      is_vreg = true;
      break;
    case 3:
      is_vec = true;
      break;
    case 4:
      size = xlen;
      prefix = 'c';
      break;
    default:
      assert("can't been here" && 0);
      break;
    }

    if (!show_vec && (is_vreg || is_vec)) {
      /*
        fprintf(log_file, " e%ld %s%ld l%ld",
                (long)p->VU.vsew,
                p->VU.vflmul < 1 ? "mf" : "m",
                p->VU.vflmul < 1 ? (long)(1 / p->VU.vflmul) : (long)p->VU.vflmul,
                (long)p->VU.vl->read()); */
        show_vec = true;
    }

    if (!is_vec) {
      /*
      if (prefix == 'c')
        // fprintf(log_file, " c%d_%s ", rd, csr_name(rd));
      else
        // fprintf(log_file, " %c%-2d ", prefix, rd);
        */
      if (is_vreg)
         commit_log_print_value(log_file, size, &p->VU.elt<uint8_t>(rd, 0));
      else {}
        // commit_log_print_value(log_file, size, item.second.v);
    }
  }

  for (auto item : load) {
    // fprintf(log_file, " mem ");
    // commit_log_print_value(log_file, xlen, std::get<0>(item));
  }

  for (auto item : store) {
    // fprintf(log_file, " mem ");
    // commit_log_print_value(log_file, xlen, std::get<0>(item));
    // fprintf(log_file, " ");
    // commit_log_print_value(log_file, std::get<2>(item) << 3, std::get<1>(item));
  }
  // fprintf(log_file, "\n");
}

inline void processor_t::update_histogram(reg_t pc)
{
  if (histogram_enabled)
    pc_histogram[pc]++;
}

// These two functions are expected to be inlined by the compiler separately in
// the processor_t::step() loop. The logged variant is used in the slow path
static inline reg_t execute_insn_fast(processor_t* p, reg_t pc, insn_fetch_t fetch) {
  return fetch.func(p, fetch.insn, pc);
}


static inline reg_t execute_insn_logged(processor_t* p, reg_t pc, insn_fetch_t fetch)
{
  if (p->get_log_commits_enabled()) {
    commit_log_reset(p);
    commit_log_stash_privilege(p);
    capture_rvfi_pre_execution(p, pc, fetch.insn);
  }

  reg_t npc;
  try {
    npc = fetch.func(p, fetch.insn, pc);
    if (npc != PC_SERIALIZE_BEFORE) {
      if (p->get_log_commits_enabled()) {
        g_rvfi.pc_wdata = npc;
        update_rvfi_post_execution(p);
        output_rvfi_signals(p->get_log_file());
        commit_log_print_insn(p, pc, fetch.insn);
      }
     }
  } catch (wait_for_interrupt_t &t) {
      if (p->get_log_commits_enabled()) {

        commit_log_print_insn(p, pc, fetch.insn);
      }
      throw;
  } catch(mem_trap_t& t) {
      //handle segfault in midlle of vector load/store
      if (p->get_log_commits_enabled()) {
        for (auto item : p->get_state()->log_reg_write) {
          if ((item.first & 3) == 3) {
            commit_log_print_insn(p, pc, fetch.insn);
            break;
          }
        }
      }
      throw;
  } catch(...) {
    throw;
  }
  p->update_histogram(pc);

  return npc;
}

bool processor_t::slow_path() const
{
  return debug || state.single_step != state.STEP_NONE || state.debug_mode ||
         log_commits_enabled || histogram_enabled || in_wfi || check_triggers_icount;
}

// fetch/decode/execute loop
void processor_t::step(size_t n)
{
  mmu_t* _mmu = mmu;

  if (!state.debug_mode) {
    if (halt_request == HR_REGULAR) {
      enter_debug_mode(DCSR_CAUSE_DEBUGINT, 0);
    } else if (halt_request == HR_GROUP) {
      enter_debug_mode(DCSR_CAUSE_GROUP, 0);
    } else if (halt_on_reset) {
      halt_on_reset = false;
      enter_debug_mode(DCSR_CAUSE_HALT, 0);
    }
  }

  if (extension_enabled(EXT_ZICCID)) {
    // Ziccid requires stores eventually become visible to instruction fetch,
    // so periodically flush the I$
    if (ziccid_flush_count-- == 0) {
      ziccid_flush_count += ZICCID_FLUSH_PERIOD;
      _mmu->flush_icache();
    }
  }

  while (n > 0) {
    size_t instret = 0;
    reg_t pc = state.pc;
    state.prv_changed = false;
    state.v_changed = false;

    #define advance_pc() \
      if (unlikely(invalid_pc(pc))) { \
        switch (pc) { \
          case PC_SERIALIZE_BEFORE: state.serialized = true; break; \
          case PC_SERIALIZE_AFTER: ++instret; break; \
          default: abort(); \
        } \
        pc = state.pc; \
        break; \
      } else { \
        state.pc = pc; \
        instret++; \
      }

    try
    {
      take_pending_interrupt();

      check_if_lpad_required();

      if (unlikely(slow_path()))
      {
        // Main simulation loop, slow path.
        while (instret < n)
        {
          if (unlikely(!state.serialized && state.single_step == state.STEP_STEPPED)) {
            state.single_step = state.STEP_NONE;
            if (!state.debug_mode) {
              enter_debug_mode(DCSR_CAUSE_STEP, 0);
              // enter_debug_mode changed state.pc, so we can't just continue.
              break;
            }
          }

          if (unlikely(state.single_step == state.STEP_STEPPING)) {
            state.single_step = state.STEP_STEPPED;
          }

          if (!state.serialized && check_triggers_icount) {
            auto match = TM.detect_icount_match();
            if (match.has_value()) {
              assert(match->timing == triggers::TIMING_BEFORE);
              throw triggers::matched_t((triggers::operation_t)0, 0, match->action, state.v);
            }
          }

          // debug mode wfis must nop
          if (unlikely(in_wfi && !state.debug_mode)) {
            throw wait_for_interrupt_t();
          }

          in_wfi = false;
          insn_fetch_t fetch = mmu->load_insn(pc);
          if (debug && !state.serialized)
            disasm(fetch.insn);
          pc = execute_insn_logged(this, pc, fetch);
          advance_pc();

          // Resume from debug mode in critical error
          if (state.critical_error && !state.debug_mode) {
            if (state.dcsr->read() & DCSR_CETRIG) {
              enter_debug_mode(DCSR_CAUSE_EXTCAUSE, DCSR_EXTCAUSE_CRITERR);
            } else {
              // Handling of critical error is implementation defined
              // For now just enter debug mode
              enter_debug_mode(DCSR_CAUSE_HALT, 0);
            }
          }
        }
      }
      else while (instret < n)
      {
        // Main simulation loop, fast path.
        for (auto ic_entry = _mmu->access_icache(pc); ; ) {
          auto fetch = ic_entry->data;
          pc = execute_insn_fast(this, pc, fetch);
          ic_entry = ic_entry->next;
          if (unlikely(ic_entry->tag != pc))
            break;
          if (unlikely(instret + 1 == n))
            break;
          instret++;
          state.pc = pc;
        }

        advance_pc();
      }
    }
    catch(trap_t& t)
    {
      take_trap(t, pc);
      n = instret;

      // If critical error then enter debug mode critical error trigger enabled
      if (state.critical_error) {
        if (state.dcsr->read() & DCSR_CETRIG) {
          enter_debug_mode(DCSR_CAUSE_EXTCAUSE, DCSR_EXTCAUSE_CRITERR);
        } else {
          // Handling of critical error is implementation defined
          // For now just enter debug mode
          enter_debug_mode(DCSR_CAUSE_HALT, 0);
        }
      }
      // Trigger action takes priority over single step
      auto match = TM.detect_trap_match(t);
      if (match.has_value())
        take_trigger_action(match->action, 0, state.pc, 0);
      else if (unlikely(state.single_step == state.STEP_STEPPED)) {
        state.single_step = state.STEP_NONE;
        enter_debug_mode(DCSR_CAUSE_STEP, 0);
      }
    }
    catch (triggers::matched_t& t)
    {
      take_trigger_action(t.action, t.address, pc, t.gva);
    }
    catch(trap_debug_mode&)
    {
      enter_debug_mode(DCSR_CAUSE_SWBP, 0);
    }
    catch (wait_for_interrupt_t &t)
    {
      // Return to the outer simulation loop, which gives other devices/harts a
      // chance to generate interrupts.
      //
      // In the debug ROM this prevents us from wasting time looping, but also
      // allows us to switch to other threads only once per idle loop in case
      // there is activity.
      n = ++instret;
      in_wfi = true;
    }

    state.minstret->bump((state.mcountinhibit->read() & MCOUNTINHIBIT_IR) ? 0 : instret);

    // Model a hart whose CPI is 1.
    state.mcycle->bump((state.mcountinhibit->read() & MCOUNTINHIBIT_CY) ? 0 : instret);

    n -= instret;
  }
}