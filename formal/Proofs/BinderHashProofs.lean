import Proofs.IrWp
import Specs.BinderHashSpec

set_option autoImplicit false

namespace BinderHashProofs

open Ir Ir.Code BarlineLeanProofs BinderHashSpec

theorem binder_info_hash_spec {W : World} {m : Mem} (bi : UInt32) :
    Spec W wcheck wcheck.at.binder_bits.binder_info_hash [.int (bi.toNat : Int)] m
      fun v n => v = some (.int ((binderInfoHash bi).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 4 ?_
  let b : UInt32 := bi &&& 255
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u32_and bi 255 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_eq b 0 (by ir_opnd) (by ir_opnd) ?_
  refine wp_cbr_bool (b == 0) (by ir_opnd) (fun h0 => ?_) (fun h0 => ?_)
  · refine wpBlock_step_ret (b := 1) rfl rfl rfl rfl ?_
    simp [binderInfoHash, b, h0]
  · refine wpBlock_step_open (b := 2) rfl ?_
    refine wp_u32_eq b 1 (by ir_opnd) (by ir_opnd) ?_
    refine wp_cbr_bool (b == 1) (by ir_opnd) (fun h1 => ?_) (fun h1 => ?_)
    · refine wpBlock_step_ret (b := 3) rfl rfl rfl rfl ?_
      simp [binderInfoHash, b, h0, h1]
    · refine wpBlock_step_open (b := 4) rfl ?_
      refine wp_u32_eq b 2 (by ir_opnd) (by ir_opnd) ?_
      refine wp_cbr_bool (b == 2) (by ir_opnd) (fun h2 => ?_) (fun h2 => ?_)
      · refine wpBlock_step_ret (b := 5) rfl rfl rfl rfl ?_
        simp [binderInfoHash, b, h0, h1, h2]
      · refine wpBlock_step_ret (b := 6) rfl rfl rfl rfl ?_
        simp [binderInfoHash, b, h0, h1, h2]

theorem binder_is_explicit_spec {W : World} {m : Mem} (bi : UInt32) :
    Spec W wcheck wcheck.at.binder_bits.binder_is_explicit [.int (bi.toNat : Int)] m
      fun v n => v = some (.int ((binderIsExplicit bi).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 6 ?_
  let bs := ((Fn.body wcheck.binder_bits.binder_is_explicit).getD #[]).toList
  let b : UInt32 := bi &&& 255
  have h4 : ∀ {k : Nat} (e : Names) (fl : Bool),
      fl = (b == 1 || b == 2 || b == 3) →
      wpBlock W.toFixed wcheck.tables (Callee W wcheck)
        (fun v k => v = some (.int ((binderIsExplicit bi).toNat : Int)) ∧ k = m)
        bs (k + 2) 4 [.bool fl] e m := by
    intro k e fl hfl
    subst hfl
    refine wpBlock_step_open (b := 4) rfl ?_
    simp only [wcheck_bind_cons, wcheck_bind_nil]
    refine wp_cbr_bool (b == 1 || b == 2 || b == 3) (by ir_opnd) (fun ht => ?_) (fun hf => ?_)
    · refine wpBlock_step_ret (b := 1) rfl rfl rfl rfl ?_
      simp [binderIsExplicit, b, ht]
    · refine wpBlock_step_ret (b := 2) rfl rfl rfl rfl ?_
      simp [binderIsExplicit, b, hf]
  have h6 : ∀ {k : Nat} (e : Names) (fl : Bool),
      fl = (b == 1 || b == 2) →
      Names.val e 1 = .int (b.toNat : Int) →
      wpBlock W.toFixed wcheck.tables (Callee W wcheck)
        (fun v k => v = some (.int ((binderIsExplicit bi).toNat : Int)) ∧ k = m)
        bs (k + 4) 6 [.bool fl] e m := by
    intro k e fl hfl hv1
    subst hfl
    refine wpBlock_step_open (b := 6) rfl ?_
    simp only [wcheck_bind_cons, wcheck_bind_nil]
    refine wp_cbr_bool (b == 1 || b == 2) (by ir_opnd) (fun ht => ?_) (fun hf => ?_)
    · exact h4 _ true (by simp [ht])
    · refine wpBlock_step_open (b := 3) rfl ?_
      refine wp_u32_eq b 3 (by simp [hv1]) (by ir_opnd) ?_
      have heq : (b == 1 || b == 2 || b == 3) = (b == 3) := by simp [hf]
      refine wp_end_br1 (by ir_opnd) ?_
      exact h4 _ (b == 3) heq.symm
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u32_and bi 255 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_eq b 1 (by ir_opnd) (by ir_opnd) ?_
  refine wp_cbr_bool (b == 1) (by ir_opnd) (fun h1 => ?_) (fun h1 => ?_)
  · exact h6 _ true (by simp [h1]) (by ir_opnd)
  · refine wpBlock_step_open (b := 5) rfl ?_
    refine wp_u32_eq b 2 (by ir_opnd) (by ir_opnd) ?_
    have heq : (b == 1 || b == 2) = (b == 2) := by simp [h1]
    refine wp_end_br1 (by ir_opnd) ?_
    exact h6 _ (b == 2) heq.symm (by ir_opnd)

theorem binder_is_implicit_spec {W : World} {m : Mem} (bi : UInt32) :
    Spec W wcheck wcheck.at.binder_bits.binder_is_implicit [.int (bi.toNat : Int)] m
      fun v n => v = some (.int ((binderIsImplicit bi).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u32_and bi 255 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_eq (bi &&& 255) 1 (by ir_opnd) (by ir_opnd) ?_
  refine wp_select_u32 ((bi &&& 255) == 1) 1 0 (by ir_opnd) (by ir_opnd) (by ir_opnd) ?_
  simp [binderIsImplicit]

theorem binder_is_strict_implicit_spec {W : World} {m : Mem} (bi : UInt32) :
    Spec W wcheck wcheck.at.binder_bits.binder_is_strict_implicit [.int (bi.toNat : Int)] m
      fun v n => v = some (.int ((binderIsStrictImplicit bi).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u32_and bi 255 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_eq (bi &&& 255) 2 (by ir_opnd) (by ir_opnd) ?_
  refine wp_select_u32 ((bi &&& 255) == 2) 1 0 (by ir_opnd) (by ir_opnd) (by ir_opnd) ?_
  simp [binderIsStrictImplicit]

theorem binder_is_inst_implicit_spec {W : World} {m : Mem} (bi : UInt32) :
    Spec W wcheck wcheck.at.binder_bits.binder_is_inst_implicit [.int (bi.toNat : Int)] m
      fun v n => v = some (.int ((binderIsInstImplicit bi).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u32_and bi 255 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_eq (bi &&& 255) 3 (by ir_opnd) (by ir_opnd) ?_
  refine wp_select_u32 ((bi &&& 255) == 3) 1 0 (by ir_opnd) (by ir_opnd) (by ir_opnd) ?_
  simp [binderIsInstImplicit]

end BinderHashProofs
