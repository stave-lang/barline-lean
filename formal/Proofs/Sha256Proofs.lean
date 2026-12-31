import Proofs.IrWp
import Specs.Sha256Spec

set_option autoImplicit false

namespace Sha256Proofs

open Ir Ir.Code BarlineLeanProofs Sha256Spec

/-- `rotr` is the rotation of the bits for every count, also for 0 and above 31. -/
theorem rotr_eq_rotateRight (n x : UInt32) : (rotr n x).toBitVec = x.toBitVec.rotateRight n.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.rotateRight_def, BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft]
  show (rotr n x).toNat = x.toNat >>> (n.toNat % 32) ||| (x.toNat <<< (32 - n.toNat % 32)) % 2 ^ 32
  unfold rotr
  rw [UInt32.toNat_or, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft, UInt32.toNat_sub]
  show x.toNat >>> (n.toNat % 32) ||| (x.toNat <<< (((2 ^ 32 - n.toNat + 32) % 2 ^ 32) % 32)) % 2 ^ 32 = _
  have := n.toNat_lt
  by_cases h : n.toNat % 32 = 0
  · have h1 : ((2 ^ 32 - n.toNat + 32) % 2 ^ 32) % 32 = 0 := by omega
    have h2 : (x.toNat <<< 32) % 2 ^ 32 = 0 := by rw [Nat.shiftLeft_eq, Nat.mul_mod_left]
    rw [h, h1, Nat.sub_zero, h2, Nat.shiftRight_zero, Nat.shiftLeft_zero, Nat.mod_eq_of_lt x.toNat_lt, Nat.or_self, Nat.or_zero]
  · have h1 : ((2 ^ 32 - n.toNat + 32) % 2 ^ 32) % 32 = 32 - n.toNat % 32 := by omega
    rw [h1]

theorem rotr32_spec {W : World} {m : Mem} (x n : UInt32) :
    Spec W wcheck wcheck.at.sha256.rotr32 [.int (x.toNat : Int), .int (n.toNat : Int)] m
      fun v k => v = some (.int ((rotr n x).toNat : Int)) ∧ k = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u32_shrWrap x n (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_subWrap 32 n (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_shlWrap x (32 - n) (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_or (x >>> n) (x <<< (32 - n)) (by ir_opnd) (by ir_opnd) ?_
  simp [rotr]

theorem choose_spec {W : World} {m : Mem} (x y z : UInt32) :
    Spec W wcheck wcheck.at.sha256.choose [.int (x.toNat : Int), .int (y.toNat : Int), .int (z.toNat : Int)] m
      fun v k => v = some (.int ((ch x y z).toNat : Int)) ∧ k = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u32_and x y (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_not x (by ir_opnd) ?_
  refine wp_u32_and (~~~x) z (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_xor (x &&& y) (~~~x &&& z) (by ir_opnd) (by ir_opnd) ?_
  simp [ch]

theorem majority_spec {W : World} {m : Mem} (x y z : UInt32) :
    Spec W wcheck wcheck.at.sha256.majority [.int (x.toNat : Int), .int (y.toNat : Int), .int (z.toNat : Int)] m
      fun v k => v = some (.int ((maj x y z).toNat : Int)) ∧ k = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u32_and x y (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_and x z (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_xor (x &&& y) (x &&& z) (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_and y z (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_xor ((x &&& y) ^^^ (x &&& z)) (y &&& z) (by ir_opnd) (by ir_opnd) ?_
  simp [maj]

/-- `rotr32` takes any two `u32`. -/
theorem rotr32_fits (x n : UInt32) :
    wcheck.sha256.rotr32.head.fits wcheck.tables.types [.int (x.toNat : Int), .int (n.toNat : Int)] (some 1) = true := by
  show ((IT.mk false 32).fits (x.toNat : Int) && ((IT.mk false 32).fits (n.toNat : Int) && true)) && true = true
  rw [u32_fits, u32_fits]; rfl

theorem big_sigma0_spec {W : World} {m : Mem} (x : UInt32) :
    Spec W wcheck wcheck.at.sha256.big_sigma0 [.int (x.toNat : Int)] m
      fun v k => v = some (.int ((bigSigma0 x).toNat : Int)) ∧ k = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_call (rotr32_spec x 2) rfl rfl (by ir_opnd) (rotr32_fits x 2) ?_
  refine wp_call (rotr32_spec x 13) rfl rfl (by ir_opnd) (rotr32_fits x 13) ?_
  refine wp_u32_xor (rotr 2 x) (rotr 13 x) (by ir_opnd) (by ir_opnd) ?_
  refine wp_call (rotr32_spec x 22) rfl rfl (by ir_opnd) (rotr32_fits x 22) ?_
  refine wp_u32_xor (rotr 2 x ^^^ rotr 13 x) (rotr 22 x) (by ir_opnd) (by ir_opnd) ?_
  simp [bigSigma0]

theorem big_sigma1_spec {W : World} {m : Mem} (x : UInt32) :
    Spec W wcheck wcheck.at.sha256.big_sigma1 [.int (x.toNat : Int)] m
      fun v k => v = some (.int ((bigSigma1 x).toNat : Int)) ∧ k = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_call (rotr32_spec x 6) rfl rfl (by ir_opnd) (rotr32_fits x 6) ?_
  refine wp_call (rotr32_spec x 11) rfl rfl (by ir_opnd) (rotr32_fits x 11) ?_
  refine wp_u32_xor (rotr 6 x) (rotr 11 x) (by ir_opnd) (by ir_opnd) ?_
  refine wp_call (rotr32_spec x 25) rfl rfl (by ir_opnd) (rotr32_fits x 25) ?_
  refine wp_u32_xor (rotr 6 x ^^^ rotr 11 x) (rotr 25 x) (by ir_opnd) (by ir_opnd) ?_
  simp [bigSigma1]

theorem small_sigma0_spec {W : World} {m : Mem} (x : UInt32) :
    Spec W wcheck wcheck.at.sha256.small_sigma0 [.int (x.toNat : Int)] m
      fun v k => v = some (.int ((smallSigma0 x).toNat : Int)) ∧ k = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_call (rotr32_spec x 7) rfl rfl (by ir_opnd) (rotr32_fits x 7) ?_
  refine wp_call (rotr32_spec x 18) rfl rfl (by ir_opnd) (rotr32_fits x 18) ?_
  refine wp_u32_xor (rotr 7 x) (rotr 18 x) (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_shrWrap x 3 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_xor (rotr 7 x ^^^ rotr 18 x) (x >>> 3) (by ir_opnd) (by ir_opnd) ?_
  simp [smallSigma0, shr]

theorem small_sigma1_spec {W : World} {m : Mem} (x : UInt32) :
    Spec W wcheck wcheck.at.sha256.small_sigma1 [.int (x.toNat : Int)] m
      fun v k => v = some (.int ((smallSigma1 x).toNat : Int)) ∧ k = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_call (rotr32_spec x 17) rfl rfl (by ir_opnd) (rotr32_fits x 17) ?_
  refine wp_call (rotr32_spec x 19) rfl rfl (by ir_opnd) (rotr32_fits x 19) ?_
  refine wp_u32_xor (rotr 17 x) (rotr 19 x) (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_shrWrap x 10 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_xor (rotr 17 x ^^^ rotr 19 x) (x >>> 10) (by ir_opnd) (by ir_opnd) ?_
  simp [smallSigma1, shr]

end Sha256Proofs
