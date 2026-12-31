import Proofs.IrTrap
import Specs.ByteClassSpec

set_option autoImplicit false

namespace ByteClassProofs

open Ir Ir.Code BarlineLeanProofs ByteClassSpec

theorem hexLower_digit : ∀ n : Fin 16,
    (hexLower (UInt8.ofNat n.val)).toNat = ("0123456789abcdef".toList.map Char.toNat)[n.val]! := by
  decide

/-- The callers pass half a byte, which is below 16. Above 168 see `hex_lower_traps`. -/
theorem hex_lower_spec {W : World} {m : Mem} (n : UInt8) (hn : n ≤ 168) :
    Spec W wcheck wcheck.at.bytes_util.hex_lower [.int (n.toNat : Int)] m
      fun v k => v = some (.int ((hexLower n).toNat : Int)) ∧ k = m := by
  refine of_wp_wcheck rfl rfl rfl 3 ?_
  have hle : n.toNat ≤ 168 := UInt8.le_iff_toNat_le.mp hn
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u8_lt n 10 (by ir_opnd) (by ir_opnd) ?_
  refine wp_cbr_bool (decide (n < 10)) (by ir_opnd) (fun hb => ?_) (fun hb => ?_)
  · have hlt : n.toNat < 10 := UInt8.lt_iff_toNat_lt.mp (of_decide_eq_true hb)
    refine wpBlock_step_open (b := 1) rfl ?_
    refine wp_u8_add 48 n (show 48 + n.toNat < 256 by omega) (by ir_opnd) (by ir_opnd) ?_
    refine wp_end_br1 (by ir_opnd) ?_
    refine wpBlock_step_open (b := 3) rfl ?_
    simp [hexLower, of_decide_eq_true hb]
  · refine wpBlock_step_open (b := 2) rfl ?_
    refine wp_u8_add 87 n (show 87 + n.toNat < 256 by omega) (by ir_opnd) (by ir_opnd) ?_
    refine wp_end_br1 (by ir_opnd) ?_
    refine wpBlock_step_open (b := 3) rfl ?_
    simp [hexLower, of_decide_eq_false hb]

/-- `87 + n` does not fit into a `u8`: the function traps and returns nothing. -/
theorem hex_lower_traps {W : World} {m : Mem} (n : UInt8) (hn : 168 < n) (c : Choice) (s : State)
    (hs : start wcheck c wcheck.at.bytes_util.hex_lower [.int (n.toNat : Int)] m = some s) :
    Traps W .overflow s := by
  have hlt : 168 < n.toNat := UInt8.lt_iff_toNat_lt.mp hn
  refine traps_start rfl rfl rfl (by simp) (fun fr k ha => ?_) c s hs
  refine traps_inst (v := .bool false) ha rfl rfl (by decide) (fun fill => ?_) (fun fr ha => ?_)
  · show Act.val (some (.bool ((if (n.toNat : Int) < 10 then (1 : Int) else 0) != 0))) k = _
    rw [ite_eq_right (by omega)]; rfl
  refine traps_cbr (v := false) ha rfl rfl rfl rfl rfl (fun fr ha => ?_)
  refine traps_here ha rfl rfl (by decide) (fun fill => ?_)
  show Res.act (.int false .w8) k ((IT.mk false 8).keep ((87 : Int) + (n.toNat : Int))) = _
  have hf : (IT.mk false 8).fits ((87 : Int) + (n.toNat : Int)) = false := by
    rw [Bool.eq_false_iff]
    intro h
    have h2 : (87 : Int) + (n.toNat : Int) ≤ 255 := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    omega
  rw [IT.keep, hf]; rfl

theorem is_space_byte_spec {W : World} {m : Mem} (b : UInt8) :
    Spec W wcheck wcheck.at.olean_io.is_space_byte [.int (b.toNat : Int)] m
      fun v k => v = some (.bool (isSpaceByte b)) ∧ k = m := by
  refine of_wp_wcheck rfl rfl rfl 5 ?_
  let bs := ((Fn.body wcheck.olean_io.is_space_byte).getD #[]).toList
  let Q : Post := fun v k => v = some (.bool (isSpaceByte b)) ∧ k = m
  have h2 : ∀ {k : Nat} (e : Names) (x : Bool), x = isSpaceByte b →
      wpBlock W.toFixed wcheck.tables (Callee W wcheck) Q bs (k + 1) 2 [.bool x] e m := by
    intro k e x hx
    refine wpBlock_step_open (b := 2) rfl ?_
    simp [Q, hx]
  have h4 : ∀ {k : Nat} (e : Names) (x : Bool), e.val 0 = .int (b.toNat : Int) → (x || b == 13) = isSpaceByte b →
      wpBlock W.toFixed wcheck.tables (Callee W wcheck) Q bs (k + 3) 4 [.bool x] e m := by
    intro k e x e0 hx
    refine wpBlock_step_open (b := 4) rfl ?_
    simp only [wcheck_bind_cons, wcheck_bind_nil]
    refine wp_cbr_bool x (by ir_look) (fun hb => ?_) (fun hb => ?_)
    · exact h2 _ true (by rw [← hx, hb]; rfl)
    · refine wpBlock_step_open (b := 1) rfl ?_
      refine wp_u8_eq b 13 (by ir_look) (by ir_look) ?_
      refine wp_end_br1 (by ir_look) ?_
      exact h2 _ (b == 13) (by rw [← hx, hb]; rfl)
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u8_eq b 32 (by ir_look) (by ir_look) ?_
  refine wp_cbr_bool (b == 32) (by ir_look) (fun hb => ?_) (fun hb => ?_)
  · exact h4 _ true (by ir_look) (by simp [isSpaceByte, hb])
  · refine wpBlock_step_open (b := 3) rfl ?_
    refine wp_u8_eq b 9 (by ir_look) (by ir_look) ?_
    refine wp_end_br1 (by ir_look) ?_
    exact h4 _ (b == 9) (by ir_look) (by simp [isSpaceByte, hb])

theorem is_ident_byte_spec {W : World} {m : Mem} (b : UInt8) :
    Spec W wcheck wcheck.at.olean_io.is_ident_byte [.int (b.toNat : Int)] m
      fun v k => v = some (.bool (isIdentByte b)) ∧ k = m := by
  refine of_wp_wcheck rfl rfl rfl 17 ?_
  let bs := ((Fn.body wcheck.olean_io.is_ident_byte).getD #[]).toList
  let Q : Post := fun v k => v = some (.bool (isIdentByte b)) ∧ k = m
  -- At each join `x` stands for the tests before it; the rest of the chain is still to come
  let upper : Bool := decide (65 ≤ b) && decide (b ≤ 90)
  let lower : Bool := decide (97 ≤ b) && decide (b ≤ 122)
  let digit : Bool := decide (48 ≤ b) && decide (b ≤ 57)
  let r5 : Bool := b == 39 || b == 46
  let r4 : Bool := b == 95 || r5
  have whole : (upper || lower || digit || r4) = isIdentByte b := by
    simp only [isIdentByte, upper, lower, digit, r4, r5, Bool.or_assoc]
  have h2 : ∀ {k : Nat} (e : Names) (x : Bool), x = isIdentByte b →
      wpBlock W.toFixed wcheck.tables (Callee W wcheck) Q bs (k + 1) 2 [.bool x] e m := by
    intro k e x hx
    refine wpBlock_step_open (b := 2) rfl ?_
    simp [Q, hx]
  have h4 : ∀ {k : Nat} (e : Names) (x : Bool), e.val 0 = .int (b.toNat : Int) → (x || b == 46) = isIdentByte b →
      wpBlock W.toFixed wcheck.tables (Callee W wcheck) Q bs (k + 3) 4 [.bool x] e m := by
    intro k e x e0 hx
    refine wpBlock_step_open (b := 4) rfl ?_
    simp only [wcheck_bind_cons, wcheck_bind_nil]
    refine wp_cbr_bool x (by ir_look) (fun hb => ?_) (fun hb => ?_)
    · exact h2 _ true (by rw [← hx, hb]; rfl)
    · refine wpBlock_step_open (b := 1) rfl ?_
      refine wp_u8_eq b 46 (by ir_look) (by ir_look) ?_
      refine wp_end_br1 (by ir_look) ?_
      exact h2 _ (b == 46) (by rw [← hx, hb]; rfl)
  have h6 : ∀ {k : Nat} (e : Names) (x : Bool), e.val 0 = .int (b.toNat : Int) → (x || r5) = isIdentByte b →
      wpBlock W.toFixed wcheck.tables (Callee W wcheck) Q bs (k + 5) 6 [.bool x] e m := by
    intro k e x e0 hx
    refine wpBlock_step_open (b := 6) rfl ?_
    simp only [wcheck_bind_cons, wcheck_bind_nil]
    refine wp_cbr_bool x (by ir_look) (fun hb => ?_) (fun hb => ?_)
    · exact h4 _ true (by ir_look) (by rw [← hx, hb]; rfl)
    · refine wpBlock_step_open (b := 3) rfl ?_
      refine wp_u8_eq b 39 (by ir_look) (by ir_look) ?_
      refine wp_end_br1 (by ir_look) ?_
      exact h4 _ (b == 39) (by ir_look) (by rw [← hx, hb]; rfl)
  have h8 : ∀ {k : Nat} (e : Names) (x : Bool), e.val 0 = .int (b.toNat : Int) → (x || r4) = isIdentByte b →
      wpBlock W.toFixed wcheck.tables (Callee W wcheck) Q bs (k + 7) 8 [.bool x] e m := by
    intro k e x e0 hx
    refine wpBlock_step_open (b := 8) rfl ?_
    simp only [wcheck_bind_cons, wcheck_bind_nil]
    refine wp_cbr_bool x (by ir_look) (fun hb => ?_) (fun hb => ?_)
    · exact h6 _ true (by ir_look) (by rw [← hx, hb]; rfl)
    · refine wpBlock_step_open (b := 5) rfl ?_
      refine wp_u8_eq b 95 (by ir_look) (by ir_look) ?_
      refine wp_end_br1 (by ir_look) ?_
      exact h6 _ (b == 95) (by ir_look) (by rw [← hx, hb]; rfl)
  have h16 : ∀ {k : Nat} (e : Names) (x : Bool), e.val 0 = .int (b.toNat : Int) → (x || r4) = isIdentByte b →
      wpBlock W.toFixed wcheck.tables (Callee W wcheck) Q bs (k + 8) 16 [.bool x] e m := by
    intro k e x e0 hx
    refine wpBlock_step_open (b := 16) rfl ?_
    simp only [wcheck_bind_cons, wcheck_bind_nil]
    refine wp_end_br1 (by ir_look) ?_
    exact h8 _ x (by ir_look) hx
  have h10 : ∀ {k : Nat} (e : Names) (x : Bool), e.val 0 = .int (b.toNat : Int) → (x || digit || r4) = isIdentByte b →
      wpBlock W.toFixed wcheck.tables (Callee W wcheck) Q bs (k + 11) 10 [.bool x] e m := by
    intro k e x e0 hx
    refine wpBlock_step_open (b := 10) rfl ?_
    simp only [wcheck_bind_cons, wcheck_bind_nil]
    refine wp_cbr_bool x (by ir_look) (fun hb => ?_) (fun hb => ?_)
    · exact h8 _ true (by ir_look) (by rw [← hx, hb]; rfl)
    · refine wpBlock_step_open (b := 7) rfl ?_
      refine wp_u8_ge b 48 (by ir_look) (by ir_look) ?_
      refine wp_cbr_bool (decide (48 ≤ b)) (by ir_look) (fun hc => ?_) (fun hc => ?_)
      · refine wpBlock_step_open (b := 15) rfl ?_
        refine wp_u8_le b 57 (by ir_look) (by ir_look) ?_
        refine wp_end_br1 (by ir_look) ?_
        exact h16 _ (decide (b ≤ 57)) (by ir_look) (by rw [← hx, hb]; simp only [digit, hc, Bool.true_and, Bool.false_or])
      · exact h16 _ false (by ir_look) (by rw [← hx, hb]; simp only [digit, hc, Bool.false_and, Bool.false_or])
  have h14 : ∀ {k : Nat} (e : Names) (x : Bool), e.val 0 = .int (b.toNat : Int) → (x || digit || r4) = isIdentByte b →
      wpBlock W.toFixed wcheck.tables (Callee W wcheck) Q bs (k + 12) 14 [.bool x] e m := by
    intro k e x e0 hx
    refine wpBlock_step_open (b := 14) rfl ?_
    simp only [wcheck_bind_cons, wcheck_bind_nil]
    refine wp_end_br1 (by ir_look) ?_
    exact h10 _ x (by ir_look) hx
  have h12 : ∀ {k : Nat} (e : Names) (x : Bool), e.val 0 = .int (b.toNat : Int) → (x || lower || digit || r4) = isIdentByte b →
      wpBlock W.toFixed wcheck.tables (Callee W wcheck) Q bs (k + 15) 12 [.bool x] e m := by
    intro k e x e0 hx
    refine wpBlock_step_open (b := 12) rfl ?_
    simp only [wcheck_bind_cons, wcheck_bind_nil]
    refine wp_cbr_bool x (by ir_look) (fun hb => ?_) (fun hb => ?_)
    · exact h10 _ true (by ir_look) (by rw [← hx, hb]; rfl)
    · refine wpBlock_step_open (b := 9) rfl ?_
      refine wp_u8_ge b 97 (by ir_look) (by ir_look) ?_
      refine wp_cbr_bool (decide (97 ≤ b)) (by ir_look) (fun hc => ?_) (fun hc => ?_)
      · refine wpBlock_step_open (b := 13) rfl ?_
        refine wp_u8_le b 122 (by ir_look) (by ir_look) ?_
        refine wp_end_br1 (by ir_look) ?_
        exact h14 _ (decide (b ≤ 122)) (by ir_look) (by rw [← hx, hb]; simp only [lower, hc, Bool.true_and, Bool.false_or])
      · exact h14 _ false (by ir_look) (by rw [← hx, hb]; simp only [lower, hc, Bool.false_and, Bool.false_or])
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u8_ge b 65 (by ir_look) (by ir_look) ?_
  refine wp_cbr_bool (decide (65 ≤ b)) (by ir_look) (fun hc => ?_) (fun hc => ?_)
  · refine wpBlock_step_open (b := 11) rfl ?_
    refine wp_u8_le b 90 (by ir_look) (by ir_look) ?_
    refine wp_end_br1 (by ir_look) ?_
    exact h12 _ (decide (b ≤ 90)) (by ir_look) (by rw [← whole]; simp only [upper, hc, Bool.true_and])
  · exact h12 _ false (by ir_look) (by rw [← whole]; simp only [upper, hc, Bool.false_and])

end ByteClassProofs
