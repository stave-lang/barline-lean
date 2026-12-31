import Proofs.LevelDataProofs
import Specs.OleanWordSpec

set_option autoImplicit false

namespace OleanWordProofs

open Ir Ir.Code BarlineLeanProofs LevelDataProofs OleanWordSpec

-- What the reader makes of a word of the writer
theorem isImm_wImm (v : UInt64) : isImm (wImm v) = true := by
  unfold isImm wImm
  rw [beq_iff_eq, UInt64.toNat_ofNat']; omega

theorem immVal_wImm (v : UInt64) (h : v.toNat < 2 ^ 63) : immVal (wImm v) = v := by
  apply UInt64.toNat_inj.mp
  unfold immVal wImm
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat']; omega

theorem levelDataZero_eq : levelDataZero = 2221 := by decide

theorem is_imm_spec {W : World} {m : Mem} (w : UInt64) :
    Spec W wcheck wcheck.at.olean_io.is_imm [.int (w.toNat : Int)] m
      fun v n => v = some (.bool (isImm w)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u64_and w 1 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_eq (w &&& 1) 1 (by ir_opnd) (by ir_opnd) ?_
  have heq : (w &&& 1 == 1) = isImm w := by
    unfold isImm
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_and]
    show w.toNat &&& (2 ^ 1 - 1) = 1 ↔ _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  rw [heq]
  simp

theorem imm_val_spec {W : World} {m : Mem} (w : UInt64) :
    Spec W wcheck wcheck.at.olean_io.imm_val [.int (w.toNat : Int)] m
      fun v n => v = some (.int ((immVal w).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u64_shrWrap w 1 (by ir_opnd) (by ir_opnd) ?_
  have heq : w >>> 1 = immVal w := by
    have := w.toNat_lt
    apply UInt64.toNat_inj.mp
    unfold immVal
    rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat']
    show w.toNat >>> 1 = w.toNat / 2 % 2 ^ 64
    rw [Nat.shiftRight_eq_div_pow]; omega
  rw [heq]
  simp

theorem w_imm_spec {W : World} {m : Mem} (x : UInt64) :
    Spec W wcheck wcheck.at.olean_io.w_imm [.int (x.toNat : Int)] m
      fun v n => v = some (.int ((wImm x).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u64_shlWrap x 1 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_or (x <<< 1) 1 (by ir_opnd) (by ir_opnd) ?_
  have heq : x <<< 1 ||| 1 = wImm x := by
    apply UInt64.toNat_inj.mp
    unfold wImm
    rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat']
    show x.toNat <<< 1 % 2 ^ 64 ||| 1 = _
    have h1 : x.toNat <<< 1 % 2 ^ 64 = 2 ^ 1 * (x.toNat % 2 ^ 63) := by rw [Nat.shiftLeft_eq]; omega
    rw [h1, ← Nat.two_pow_add_eq_or_of_lt (by decide)]; omega
  rw [heq]
  simp

theorem w_level_data_zero_spec {W : World} {m : Mem} :
    Spec W wcheck wcheck.at.olean_io.w_level_data_zero [] m
      fun v n => v = some (.int (levelDataZero.toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  refine wp_call (level_mk_data_spec 2221 0 0 0) rfl rfl (by ir_opnd) (by decide) ?_
  simp [levelDataZero]

end OleanWordProofs
