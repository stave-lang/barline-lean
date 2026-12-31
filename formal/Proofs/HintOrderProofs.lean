import Lean.Declaration
import Proofs.IrWp
import Specs.HintOrderSpec

set_option autoImplicit false

namespace HintOrderProofs

open Ir Ir.Code BarlineLeanProofs HintOrderSpec

/-- A hint of real Lean as `arena_ast` stores it: `HINT_OPAQUE`, `HINT_ABBREV` or `HINT_REGULAR`, and the height. -/
def coded : Lean.ReducibilityHints → UInt32 × UInt32
  | .opaque => (0, 0)
  | .abbrev => (1, 0)
  | .regular h => (2, h)

theorem hintGt_eq_lt (a b : Lean.ReducibilityHints) :
    hintGt (coded a).1 (coded a).2 (coded b).1 (coded b).2 = a.lt b := by
  cases a <;> cases b <;> rfl

theorem hint_gt_spec {W : World} {m : Mem} (aKind aHeight bKind bHeight : UInt32) :
    Spec W wcheck wcheck.at.lkernel.hint_gt
      [.agg [.int (aKind.toNat : Int), .int (aHeight.toNat : Int)], .agg [.int (bKind.toNat : Int), .int (bHeight.toNat : Int)]] m
      fun v n => v = some (.bool (hintGt aKind aHeight bKind bHeight)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 13 ?_
  let bs := ((Fn.body wcheck.lkernel.hint_gt).getD #[]).toList
  let Q : Post := fun v n => v = some (.bool (hintGt aKind aHeight bKind bHeight)) ∧ n = m
  let a : Val := .agg [.int (aKind.toNat : Int), .int (aHeight.toNat : Int)]
  let b : Val := .agg [.int (bKind.toNat : Int), .int (bHeight.toNat : Int)]
  -- `last`, `third` and `second` are what is left of the chain after each of its joins
  let last : Bool := aKind == 2 && bKind == 0
  let third : Bool := if aKind == 2 && bKind == 2 then decide (aHeight > bHeight) else last
  let second : Bool := if aKind != 1 && bKind == 1 then false else third
  have h16 : ∀ {k : Nat} (e : Names) (x : Bool), x = hintGt aKind aHeight bKind bHeight →
      wpBlock W.toFixed wcheck.tables (Callee W wcheck) Q bs (k + 2) 16 [.bool x] e m := by
    intro k e x hx
    refine wpBlock_step_open (b := 16) rfl ?_
    simp only [wcheck_bind_cons, wcheck_bind_nil]
    refine wp_cbr_bool x (by ir_look) (fun hb => ?_) (fun hb => ?_)
    · refine wpBlock_step_ret (b := 13) rfl rfl rfl rfl ?_
      simp [Q, ← hx, hb]
    · refine wpBlock_step_ret (b := 14) rfl rfl rfl rfl ?_
      simp [Q, ← hx, hb]
  have h12 : ∀ {k : Nat} (e : Names) (x : Bool), e.val 0 = a → e.val 1 = b →
      (if x then decide (aHeight > bHeight) else last) = hintGt aKind aHeight bKind bHeight →
      wpBlock W.toFixed wcheck.tables (Callee W wcheck) Q bs (k + 5) 12 [.bool x] e m := by
    intro k e x e0 e1 hx
    refine wpBlock_step_open (b := 12) rfl ?_
    simp only [wcheck_bind_cons, wcheck_bind_nil]
    refine wp_cbr_bool x (by ir_look) (fun hb => ?_) (fun hb => ?_)
    · refine wpBlock_step_open (b := 9) rfl ?_
      refine wp_pair_snd (.int (aKind.toNat : Int)) (.int (aHeight.toNat : Int)) (by ir_look) ?_
      refine wp_pair_snd (.int (bKind.toNat : Int)) (.int (bHeight.toNat : Int)) (by ir_look) ?_
      refine wp_u32_gt aHeight bHeight (by ir_look) (by ir_look) ?_
      have hr : decide (aHeight > bHeight) = hintGt aKind aHeight bKind bHeight := by rw [← hx, hb]; rfl
      rw [hr]
      simp [Q]
    · refine wpBlock_step_open (b := 10) rfl ?_
      refine wp_pair_fst (.int (aKind.toNat : Int)) (.int (aHeight.toNat : Int)) (by ir_look) ?_
      refine wp_u32_eq aKind 2 (by ir_look) (by ir_look) ?_
      refine wp_cbr_bool (aKind == 2) (by ir_look) (fun hc => ?_) (fun hc => ?_)
      · refine wpBlock_step_open (b := 15) rfl ?_
        refine wp_pair_fst (.int (bKind.toNat : Int)) (.int (bHeight.toNat : Int)) (by ir_look) ?_
        refine wp_u32_eq bKind 0 (by ir_look) (by ir_look) ?_
        refine wp_end_br1 (by ir_look) ?_
        exact h16 _ (bKind == 0) (by rw [← hx, hb]; simp only [last, hc]; rfl)
      · exact h16 _ false (by rw [← hx, hb]; simp only [last, hc]; rfl)
  have h8 : ∀ {k : Nat} (e : Names) (x : Bool), e.val 0 = a → e.val 1 = b →
      (if x then false else third) = hintGt aKind aHeight bKind bHeight →
      wpBlock W.toFixed wcheck.tables (Callee W wcheck) Q bs (k + 8) 8 [.bool x] e m := by
    intro k e x e0 e1 hx
    refine wpBlock_step_open (b := 8) rfl ?_
    simp only [wcheck_bind_cons, wcheck_bind_nil]
    refine wp_cbr_bool x (by ir_look) (fun hb => ?_) (fun hb => ?_)
    · refine wpBlock_step_ret (b := 5) rfl rfl rfl rfl ?_
      simp [Q, ← hx, hb]
    · refine wpBlock_step_open (b := 6) rfl ?_
      refine wp_pair_fst (.int (aKind.toNat : Int)) (.int (aHeight.toNat : Int)) (by ir_look) ?_
      refine wp_u32_eq aKind 2 (by ir_look) (by ir_look) ?_
      refine wp_cbr_bool (aKind == 2) (by ir_look) (fun hc => ?_) (fun hc => ?_)
      · refine wpBlock_step_open (b := 11) rfl ?_
        refine wp_pair_fst (.int (bKind.toNat : Int)) (.int (bHeight.toNat : Int)) (by ir_look) ?_
        refine wp_u32_eq bKind 2 (by ir_look) (by ir_look) ?_
        refine wp_end_br1 (by ir_look) ?_
        exact h12 _ (bKind == 2) (by ir_look) (by ir_look) (by rw [← hx, hb]; simp only [third, hc]; rfl)
      · exact h12 _ false (by ir_look) (by ir_look) (by rw [← hx, hb]; simp only [third, hc]; rfl)
  have h4 : ∀ {k : Nat} (e : Names) (x : Bool), e.val 0 = a → e.val 1 = b →
      (if x then true else second) = hintGt aKind aHeight bKind bHeight →
      wpBlock W.toFixed wcheck.tables (Callee W wcheck) Q bs (k + 11) 4 [.bool x] e m := by
    intro k e x e0 e1 hx
    refine wpBlock_step_open (b := 4) rfl ?_
    simp only [wcheck_bind_cons, wcheck_bind_nil]
    refine wp_cbr_bool x (by ir_look) (fun hb => ?_) (fun hb => ?_)
    · refine wpBlock_step_ret (b := 1) rfl rfl rfl rfl ?_
      simp [Q, ← hx, hb]
    · refine wpBlock_step_open (b := 2) rfl ?_
      refine wp_pair_fst (.int (aKind.toNat : Int)) (.int (aHeight.toNat : Int)) (by ir_look) ?_
      refine wp_u32_ne aKind 1 (by ir_look) (by ir_look) ?_
      refine wp_cbr_bool (aKind != 1) (by ir_look) (fun hc => ?_) (fun hc => ?_)
      · refine wpBlock_step_open (b := 7) rfl ?_
        refine wp_pair_fst (.int (bKind.toNat : Int)) (.int (bHeight.toNat : Int)) (by ir_look) ?_
        refine wp_u32_eq bKind 1 (by ir_look) (by ir_look) ?_
        refine wp_end_br1 (by ir_look) ?_
        exact h8 _ (bKind == 1) (by ir_look) (by ir_look) (by rw [← hx, hb]; simp only [second, hc]; rfl)
      · exact h8 _ false (by ir_look) (by ir_look) (by rw [← hx, hb]; simp only [second, hc]; rfl)
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_pair_fst (.int (aKind.toNat : Int)) (.int (aHeight.toNat : Int)) (by ir_look) ?_
  refine wp_u32_eq aKind 1 (by ir_look) (by ir_look) ?_
  refine wp_cbr_bool (aKind == 1) (by ir_look) (fun hc => ?_) (fun hc => ?_)
  · refine wpBlock_step_open (b := 3) rfl ?_
    refine wp_pair_fst (.int (bKind.toNat : Int)) (.int (bHeight.toNat : Int)) (by ir_look) ?_
    refine wp_u32_ne bKind 1 (by ir_look) (by ir_look) ?_
    refine wp_end_br1 (by ir_look) ?_
    exact h4 _ (bKind != 1) (by ir_look) (by ir_look) (by simp only [hintGt, hintAbbrev, hc]; rfl)
  · exact h4 _ false (by ir_look) (by ir_look) (by simp only [hintGt, hintAbbrev, hc]; rfl)

end HintOrderProofs
