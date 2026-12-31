import Proofs.IrWp
import Specs.Utf8ScalarSpec

set_option autoImplicit false

namespace Utf8ScalarProofs

open Ir Ir.Code BarlineLeanProofs Utf8ScalarSpec

theorem rt_get_utf8_size_spec {W : World} {m : Mem} (b : UInt32) :
    Spec W wcheck wcheck.at.utf8_bits.rt_get_utf8_size [.int (b.toNat : Int)] m
      fun v n => v = some (.int ((rtGetUtf8Size b).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 7 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u32_and b 128 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_eq (b &&& 128) 0 (by ir_opnd) (by ir_opnd) ?_
  refine wp_cbr_bool ((b &&& 128) == 0) (by ir_opnd) (fun h1 => ?_) (fun h1 => ?_)
  · refine wpBlock_step_ret (b := 1) rfl rfl rfl rfl ?_
    simp [rtGetUtf8Size, h1]
  · refine wpBlock_step_open (b := 2) rfl ?_
    refine wp_u32_and b 224 (by ir_opnd) (by ir_opnd) ?_
    refine wp_u32_eq (b &&& 224) 192 (by ir_opnd) (by ir_opnd) ?_
    refine wp_cbr_bool ((b &&& 224) == 192) (by ir_opnd) (fun h2 => ?_) (fun h2 => ?_)
    · refine wpBlock_step_ret (b := 3) rfl rfl rfl rfl ?_
      simp [rtGetUtf8Size, h1, h2]
    · refine wpBlock_step_open (b := 4) rfl ?_
      refine wp_u32_and b 240 (by ir_opnd) (by ir_opnd) ?_
      refine wp_u32_eq (b &&& 240) 224 (by ir_opnd) (by ir_opnd) ?_
      refine wp_cbr_bool ((b &&& 240) == 224) (by ir_opnd) (fun h3 => ?_) (fun h3 => ?_)
      · refine wpBlock_step_ret (b := 5) rfl rfl rfl rfl ?_
        simp [rtGetUtf8Size, h1, h2, h3]
      · refine wpBlock_step_open (b := 6) rfl ?_
        refine wp_u32_and b 248 (by ir_opnd) (by ir_opnd) ?_
        refine wp_u32_eq (b &&& 248) 240 (by ir_opnd) (by ir_opnd) ?_
        refine wp_cbr_bool ((b &&& 248) == 240) (by ir_opnd) (fun h4 => ?_) (fun h4 => ?_)
        · refine wpBlock_step_ret (b := 7) rfl rfl rfl rfl ?_
          simp [rtGetUtf8Size, h1, h2, h3, h4]
        · refine wpBlock_step_open (b := 8) rfl ?_
          refine wp_u32_and b 252 (by ir_opnd) (by ir_opnd) ?_
          refine wp_u32_eq (b &&& 252) 248 (by ir_opnd) (by ir_opnd) ?_
          refine wp_cbr_bool ((b &&& 252) == 248) (by ir_opnd) (fun h5 => ?_) (fun h5 => ?_)
          · refine wpBlock_step_ret (b := 9) rfl rfl rfl rfl ?_
            simp [rtGetUtf8Size, h1, h2, h3, h4, h5]
          · refine wpBlock_step_open (b := 10) rfl ?_
            refine wp_u32_and b 254 (by ir_opnd) (by ir_opnd) ?_
            refine wp_u32_eq (b &&& 254) 252 (by ir_opnd) (by ir_opnd) ?_
            refine wp_cbr_bool ((b &&& 254) == 252) (by ir_opnd) (fun h6 => ?_) (fun h6 => ?_)
            · refine wpBlock_step_ret (b := 11) rfl rfl rfl rfl ?_
              simp [rtGetUtf8Size, h1, h2, h3, h4, h5, h6]
            · refine wpBlock_step_ret (b := 12) rfl rfl rfl rfl ?_
              simp [rtGetUtf8Size, h1, h2, h3, h4, h5, h6]

theorem char_utf8_size_spec {W : World} {m : Mem} (cp : UInt32) :
    Spec W wcheck wcheck.at.utf8_bits.char_utf8_size [.int (cp.toNat : Int)] m
      fun v n => v = some (.int ((charUtf8Size cp).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 4 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u32_lt cp 128 (by ir_opnd) (by ir_opnd) ?_
  refine wp_cbr_bool (decide (cp < 128)) (by ir_opnd) (fun h1 => ?_) (fun h1 => ?_)
  · refine wpBlock_step_ret (b := 1) rfl rfl rfl rfl ?_
    simp [charUtf8Size, of_decide_eq_true h1]
  · have hn1 : ¬ cp < 128 := of_decide_eq_false h1
    refine wpBlock_step_open (b := 2) rfl ?_
    refine wp_u32_lt cp 2048 (by ir_opnd) (by ir_opnd) ?_
    refine wp_cbr_bool (decide (cp < 2048)) (by ir_opnd) (fun h2 => ?_) (fun h2 => ?_)
    · refine wpBlock_step_ret (b := 3) rfl rfl rfl rfl ?_
      simp [charUtf8Size, hn1, of_decide_eq_true h2]
    · have hn2 : ¬ cp < 2048 := of_decide_eq_false h2
      refine wpBlock_step_open (b := 4) rfl ?_
      refine wp_u32_lt cp 65536 (by ir_opnd) (by ir_opnd) ?_
      refine wp_cbr_bool (decide (cp < 65536)) (by ir_opnd) (fun h3 => ?_) (fun h3 => ?_)
      · refine wpBlock_step_ret (b := 5) rfl rfl rfl rfl ?_
        simp [charUtf8Size, hn1, hn2, of_decide_eq_true h3]
      · have hn3 : ¬ cp < 65536 := of_decide_eq_false h3
        refine wpBlock_step_ret (b := 6) rfl rfl rfl rfl ?_
        simp [charUtf8Size, hn1, hn2, hn3]

theorem utf8_verify_2_spec {W : World} {m : Mem} (b0 b1 : UInt32) :
    Spec W wcheck wcheck.at.utf8_bits.utf8_verify_2 [.int (b0.toNat : Int), .int (b1.toNat : Int)] m
      fun v n => v = some (.int ((utf8Verify2 b0 b1).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 3 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u32_and b0 30 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_eq (b0 &&& 30) 0 (by ir_opnd) (by ir_opnd) ?_
  refine wp_cbr_bool ((b0 &&& 30) == 0) (by ir_opnd) (fun h0 => ?_) (fun h0 => ?_)
  · refine wpBlock_step_ret (b := 1) rfl rfl rfl rfl ?_
    have hz : b0 &&& 30 = 0 := beq_iff_eq.mp h0
    simp [utf8Verify2, hz]
  · refine wpBlock_step_open (b := 2) rfl ?_
    refine wp_u32_and b1 192 (by ir_opnd) (by ir_opnd) ?_
    refine wp_u32_eq (b1 &&& 192) 128 (by ir_opnd) (by ir_opnd) ?_
    have hnz : b0 &&& 30 ≠ 0 := beq_eq_false_iff_ne.mp h0
    refine wp_cbr_bool ((b1 &&& 192) == 128) (by ir_opnd) (fun h1 => ?_) (fun h1 => ?_)
    · refine wpBlock_step_ret (b := 3) rfl rfl rfl rfl ?_
      simp [utf8Verify2, hnz, h1]
    · refine wpBlock_step_ret (b := 4) rfl rfl rfl rfl ?_
      simp [utf8Verify2, h1]

theorem utf8_verify_3_spec {W : World} {m : Mem} (b0 b1 b2 : UInt32) :
    Spec W wcheck wcheck.at.utf8_bits.utf8_verify_3
      [.int (b0.toNat : Int), .int (b1.toNat : Int), .int (b2.toNat : Int)] m
      fun v n => v = some (.int ((utf8Verify3 b0 b1 b2).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 6 ?_
  let v : UInt32 := ((b0 &&& 15) <<< 12) ||| ((b1 &&& 63) <<< 6)
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u32_and b1 192 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_ne (b1 &&& 192) 128 (by ir_opnd) (by ir_opnd) ?_
  have h1' : ((b1 &&& 192) != 128) = false → ((b1 &&& 192) == 128) = true := by
    cases hc : ((b1 &&& 192) == 128) <;> simp [bne, hc]
  have h1'' : ((b1 &&& 192) != 128) = true → ((b1 &&& 192) == 128) = false := by
    cases hc : ((b1 &&& 192) == 128) <;> simp [bne, hc]
  refine wp_cbr_bool ((b1 &&& 192) != 128) (by ir_opnd) (fun h1 => ?_) (fun h1 => ?_)
  · refine wpBlock_step_ret (b := 1) rfl rfl rfl rfl ?_
    simp [utf8Verify3, h1'' h1]
  · have he1 := h1' h1
    refine wpBlock_step_open (b := 2) rfl ?_
    refine wp_u32_and b2 192 (by ir_opnd) (by ir_opnd) ?_
    refine wp_u32_ne (b2 &&& 192) 128 (by ir_opnd) (by ir_opnd) ?_
    refine wp_cbr_bool ((b2 &&& 192) != 128) (by ir_opnd) (fun h2 => ?_) (fun h2 => ?_)
    · refine wpBlock_step_ret (b := 3) rfl rfl rfl rfl ?_
      have he2 : ((b2 &&& 192) == 128) = false := by
        cases hc : ((b2 &&& 192) == 128) <;> simp [bne, hc] at h2 ⊢
      simp [utf8Verify3, he1, he2]
    · have he2 : ((b2 &&& 192) == 128) = true := by
        cases hc : ((b2 &&& 192) == 128) <;> simp [bne, hc] at h2 ⊢
      refine wpBlock_step_open (b := 4) rfl ?_
      refine wp_u32_and b0 15 (by ir_opnd) (by ir_opnd) ?_
      refine wp_u32_shlWrap (b0 &&& 15) 12 (by ir_opnd) (by ir_opnd) ?_
      refine wp_u32_and b1 63 (by ir_opnd) (by ir_opnd) ?_
      refine wp_u32_shlWrap (b1 &&& 63) 6 (by ir_opnd) (by ir_opnd) ?_
      refine wp_u32_or ((b0 &&& 15) <<< 12) ((b1 &&& 63) <<< 6) (by ir_opnd) (by ir_opnd) ?_
      refine wp_u32_lt v 2048 (by ir_opnd) (by ir_opnd) ?_
      refine wp_cbr_bool (decide (v < 2048)) (by ir_opnd) (fun hv0 => ?_) (fun hv0 => ?_)
      · refine wpBlock_step_ret (b := 5) rfl rfl rfl rfl ?_
        have hlt : v < 2048 := of_decide_eq_true hv0
        have hn : ¬ v ≥ 2048 := by intro hge; exact (Nat.not_lt_of_ge (UInt32.le_iff_toNat_le.mp hge)) (UInt32.lt_iff_toNat_lt.mp hlt)
        simp [utf8Verify3, v, he1, he2, hn]
      · have hge : v ≥ 2048 := by
          have hnl : ¬ v < 2048 := of_decide_eq_false hv0
          exact UInt32.le_iff_toNat_le.mpr (Nat.le_of_not_lt (fun h => hnl (UInt32.lt_iff_toNat_lt.mpr h)))
        refine wpBlock_step_open (b := 6) rfl ?_
        refine wp_u32_lt v 55296 (by ir_opnd) (by ir_opnd) ?_
        refine wp_cbr_bool (decide (v < 55296)) (by ir_opnd) (fun hs1 => ?_) (fun hs1 => ?_)
        · refine wpBlock_step_ret (b := 7) rfl rfl rfl rfl ?_
          simp [utf8Verify3, v, he1, he2, hge, of_decide_eq_true hs1]
        · have hns1 : ¬ v < 55296 := of_decide_eq_false hs1
          refine wpBlock_step_open (b := 8) rfl ?_
          refine wp_u32_gt v 57343 (by ir_opnd) (by ir_opnd) ?_
          refine wp_cbr_bool (decide (v > 57343)) (by ir_opnd) (fun hs2 => ?_) (fun hs2 => ?_)
          · refine wpBlock_step_ret (b := 9) rfl rfl rfl rfl ?_
            simp [utf8Verify3, v, he1, he2, hge, hns1, of_decide_eq_true hs2]
          · refine wpBlock_step_ret (b := 10) rfl rfl rfl rfl ?_
            simp [utf8Verify3, v, he1, he2, hge, hns1, of_decide_eq_false hs2]

theorem utf8_verify_4_spec {W : World} {m : Mem} (b0 b1 b2 b3 : UInt32) :
    Spec W wcheck wcheck.at.utf8_bits.utf8_verify_4
      [.int (b0.toNat : Int), .int (b1.toNat : Int), .int (b2.toNat : Int), .int (b3.toNat : Int)] m
      fun v n => v = some (.int ((utf8Verify4 b0 b1 b2 b3).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 6 ?_
  let v : UInt32 := ((b0 &&& 7) <<< 18) ||| ((b1 &&& 63) <<< 12)
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u32_and b1 192 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_ne (b1 &&& 192) 128 (by ir_opnd) (by ir_opnd) ?_
  refine wp_cbr_bool ((b1 &&& 192) != 128) (by ir_opnd) (fun h1 => ?_) (fun h1 => ?_)
  · refine wpBlock_step_ret (b := 1) rfl rfl rfl rfl ?_
    have he1 : ((b1 &&& 192) == 128) = false := by cases hc : ((b1 &&& 192) == 128) <;> simp [bne, hc] at h1 ⊢
    simp [utf8Verify4, he1]
  · have he1 : ((b1 &&& 192) == 128) = true := by cases hc : ((b1 &&& 192) == 128) <;> simp [bne, hc] at h1 ⊢
    refine wpBlock_step_open (b := 2) rfl ?_
    refine wp_u32_and b2 192 (by ir_opnd) (by ir_opnd) ?_
    refine wp_u32_ne (b2 &&& 192) 128 (by ir_opnd) (by ir_opnd) ?_
    refine wp_cbr_bool ((b2 &&& 192) != 128) (by ir_opnd) (fun h2 => ?_) (fun h2 => ?_)
    · refine wpBlock_step_ret (b := 3) rfl rfl rfl rfl ?_
      have he2 : ((b2 &&& 192) == 128) = false := by cases hc : ((b2 &&& 192) == 128) <;> simp [bne, hc] at h2 ⊢
      simp [utf8Verify4, he1, he2]
    · have he2 : ((b2 &&& 192) == 128) = true := by cases hc : ((b2 &&& 192) == 128) <;> simp [bne, hc] at h2 ⊢
      refine wpBlock_step_open (b := 4) rfl ?_
      refine wp_u32_and b3 192 (by ir_opnd) (by ir_opnd) ?_
      refine wp_u32_ne (b3 &&& 192) 128 (by ir_opnd) (by ir_opnd) ?_
      refine wp_cbr_bool ((b3 &&& 192) != 128) (by ir_opnd) (fun h3 => ?_) (fun h3 => ?_)
      · refine wpBlock_step_ret (b := 5) rfl rfl rfl rfl ?_
        have he3 : ((b3 &&& 192) == 128) = false := by cases hc : ((b3 &&& 192) == 128) <;> simp [bne, hc] at h3 ⊢
        simp [utf8Verify4, he1, he2, he3]
      · have he3 : ((b3 &&& 192) == 128) = true := by cases hc : ((b3 &&& 192) == 128) <;> simp [bne, hc] at h3 ⊢
        refine wpBlock_step_open (b := 6) rfl ?_
        refine wp_u32_and b0 7 (by ir_opnd) (by ir_opnd) ?_
        refine wp_u32_shlWrap (b0 &&& 7) 18 (by ir_opnd) (by ir_opnd) ?_
        refine wp_u32_and b1 63 (by ir_opnd) (by ir_opnd) ?_
        refine wp_u32_shlWrap (b1 &&& 63) 12 (by ir_opnd) (by ir_opnd) ?_
        refine wp_u32_or ((b0 &&& 7) <<< 18) ((b1 &&& 63) <<< 12) (by ir_opnd) (by ir_opnd) ?_
        refine wp_u32_lt v 65536 (by ir_opnd) (by ir_opnd) ?_
        refine wp_cbr_bool (decide (v < 65536)) (by ir_opnd) (fun hv0 => ?_) (fun hv0 => ?_)
        · refine wpBlock_step_ret (b := 7) rfl rfl rfl rfl ?_
          have hlt : v < 65536 := of_decide_eq_true hv0
          have hn : ¬ v ≥ 65536 := by intro hge; exact (Nat.not_lt_of_ge (UInt32.le_iff_toNat_le.mp hge)) (UInt32.lt_iff_toNat_lt.mp hlt)
          simp [utf8Verify4, v, he1, he2, he3, hn]
        · have hge : v ≥ 65536 := by
            have hnl : ¬ v < 65536 := of_decide_eq_false hv0
            exact UInt32.le_iff_toNat_le.mpr (Nat.le_of_not_lt (fun h => hnl (UInt32.lt_iff_toNat_lt.mpr h)))
          refine wpBlock_step_open (b := 8) rfl ?_
          refine wp_u32_lt v 1114112 (by ir_opnd) (by ir_opnd) ?_
          refine wp_cbr_bool (decide (v < 1114112)) (by ir_opnd) (fun hhi => ?_) (fun hhi => ?_)
          · refine wpBlock_step_ret (b := 9) rfl rfl rfl rfl ?_
            simp [utf8Verify4, v, he1, he2, he3, hge, of_decide_eq_true hhi]
          · refine wpBlock_step_ret (b := 10) rfl rfl rfl rfl ?_
            simp [utf8Verify4, v, he1, he2, he3, hge, of_decide_eq_false hhi]

theorem utf8_assemble_4_unchecked_spec {W : World} {m : Mem} (b0 b1 b2 b3 : UInt32) :
    Spec W wcheck wcheck.at.utf8_bits.utf8_assemble_4_unchecked
      [.int (b0.toNat : Int), .int (b1.toNat : Int), .int (b2.toNat : Int), .int (b3.toNat : Int)] m
      fun v n => v = some (.int ((utf8Assemble4Unchecked b0 b1 b2 b3).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u32_and b0 7 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_shlWrap (b0 &&& 7) 18 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_and b1 63 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_shlWrap (b1 &&& 63) 12 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_or ((b0 &&& 7) <<< 18) ((b1 &&& 63) <<< 12) (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_and b2 63 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_shlWrap (b2 &&& 63) 6 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_or (((b0 &&& 7) <<< 18) ||| ((b1 &&& 63) <<< 12)) ((b2 &&& 63) <<< 6) (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_and b3 63 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_or ((((b0 &&& 7) <<< 18) ||| ((b1 &&& 63) <<< 12)) ||| ((b2 &&& 63) <<< 6)) (b3 &&& 63) (by ir_opnd) (by ir_opnd) ?_
  simp [utf8Assemble4Unchecked]

end Utf8ScalarProofs
