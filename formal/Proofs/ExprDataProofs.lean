import Proofs.IrWp
import Specs.ExprDataSpec

set_option autoImplicit false

namespace ExprDataProofs

open Ir Ir.Code BarlineLeanProofs ExprDataSpec

theorem expr_mk_app_data_spec {W : World} {m : Mem} (fnData argData : UInt64) :
    Spec W wcheck wcheck.at.expr_bits.expr_mk_app_data [.int (fnData.toNat : Int), .int (argData.toNat : Int)] m
      fun v n => v = some (.int ((exprMkAppData fnData argData).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  let h0 : UInt32 := fnData.toUInt32
  let k0 : UInt32 := argData.toUInt32 * 0xcc9e2d51
  let k1 : UInt32 := k0 ^^^ (k0 >>> 15)
  let k2 : UInt32 := k1 * 0x1b873593
  let x0 : UInt32 := h0 ^^^ k2
  let x1 : UInt32 := (x0 >>> 19) ||| (x0 <<< 13)
  let x2 : UInt32 := x1 * 5 + 0xe6546b64
  let flags : UInt64 := (fnData ||| argData) &&& 0x00000F0000000000
  let d0 : UInt32 := ((fnData >>> 32) &&& 0xFF).toUInt32
  let d1 : UInt32 := ((argData >>> 32) &&& 0xFF).toUInt32
  let dm : UInt32 := if d0 < d1 then d1 else d0
  let depth : UInt32 := (if dm < 254 then dm else 254) + 1
  let r0 : UInt64 := fnData >>> 44
  let r1 : UInt64 := argData >>> 44
  let range : UInt64 := if r0 < r1 then r1 else r0
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_cast_u64_to_u32 fnData (by ir_opnd) ?_
  refine wp_cast_u64_to_u32 argData (by ir_opnd) ?_
  refine wp_u32_mulWrap argData.toUInt32 3432918353 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_shrWrap k0 15 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_xor k0 (k0 >>> 15) (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_mulWrap k1 461845907 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_xor h0 k2 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_shrWrap x0 19 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_shlWrap x0 13 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_or (x0 >>> 19) (x0 <<< 13) (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_mulWrap x1 5 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_addWrap (x1 * 5) 3864292196 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_or fnData argData (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_and (fnData ||| argData) 16492674416640 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_shrWrap fnData 32 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_and (fnData >>> 32) 255 (by ir_opnd) (by ir_opnd) ?_
  refine wp_cast_u64_to_u32 ((fnData >>> 32) &&& 255) (by ir_opnd) ?_
  refine wp_u64_shrWrap argData 32 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_and (argData >>> 32) 255 (by ir_opnd) (by ir_opnd) ?_
  refine wp_cast_u64_to_u32 ((argData >>> 32) &&& 255) (by ir_opnd) ?_
  refine wp_u32_lt d0 d1 (by ir_opnd) (by ir_opnd) ?_
  refine wp_select_u32 (decide (d0 < d1)) d1 d0 (by ir_opnd) (by ir_opnd) (by ir_opnd) ?_
  have hdm : (if decide (d0 < d1) = true then d1 else d0) = dm := by simp [dm]
  rw [hdm]
  refine wp_u32_lt dm 254 (by ir_opnd) (by ir_opnd) ?_
  refine wp_select_u32 (decide (dm < 254)) dm 254 (by ir_opnd) (by ir_opnd) (by ir_opnd) ?_
  have hdm2 : (if decide (dm < 254) = true then dm else 254) = (if dm < 254 then dm else 254) := by simp
  rw [hdm2]
  refine wp_u32_addWrap (if dm < 254 then dm else 254) 1 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_shrWrap fnData 44 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_shrWrap argData 44 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_lt r0 r1 (by ir_opnd) (by ir_opnd) ?_
  refine wp_select_u64 (decide (r0 < r1)) r1 r0 (by ir_opnd) (by ir_opnd) (by ir_opnd) ?_
  have hrng : (if decide (r0 < r1) = true then r1 else r0) = range := by simp [range]
  rw [hrng]
  refine wp_cast_u32_to_u64 x2 (by ir_opnd) ?_
  refine wp_u64_or x2.toUInt64 flags (by ir_opnd) (by ir_opnd) ?_
  refine wp_cast_u32_to_u64 depth (by ir_opnd) ?_
  refine wp_u64_shlWrap depth.toUInt64 32 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_addWrap (x2.toUInt64 ||| flags) (depth.toUInt64 <<< 32) (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_shlWrap range 44 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_addWrap ((x2.toUInt64 ||| flags) + (depth.toUInt64 <<< 32)) (range <<< 44) (by ir_opnd) (by ir_opnd) ?_
  simp [exprMkAppData, h0, k0, k1, k2, x0, x1, x2, flags, d0, d1, dm, depth, r0, r1, range]

theorem expr_data_hash_spec {W : World} {m : Mem} (d : UInt64) :
    Spec W wcheck wcheck.at.expr_bits.expr_data_hash [.int (d.toNat : Int)] m
      fun v n => v = some (.int ((exprDataHash d).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp [exprDataHash]

theorem expr_data_approx_depth_spec {W : World} {m : Mem} (d : UInt64) :
    Spec W wcheck wcheck.at.expr_bits.expr_data_approx_depth [.int (d.toNat : Int)] m
      fun v n => v = some (.int ((exprDataApproxDepth d).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u64_shrWrap d 32 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_and (d >>> 32) 255 (by ir_opnd) (by ir_opnd) ?_
  refine wp_cast_u64_to_u32 ((d >>> 32) &&& 255) (by ir_opnd) ?_
  simp [exprDataApproxDepth]

theorem expr_data_loose_bvar_range_spec {W : World} {m : Mem} (d : UInt64) :
    Spec W wcheck wcheck.at.expr_bits.expr_data_loose_bvar_range [.int (d.toNat : Int)] m
      fun v n => v = some (.int ((exprDataLooseBVarRange d).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u64_shrWrap d 44 (by ir_opnd) (by ir_opnd) ?_
  refine wp_cast_u64_to_u32 (d >>> 44) (by ir_opnd) ?_
  simp [exprDataLooseBVarRange]

theorem expr_data_has_fvar_spec {W : World} {m : Mem} (d : UInt64) :
    Spec W wcheck wcheck.at.expr_bits.expr_data_has_fvar [.int (d.toNat : Int)] m
      fun v n => v = some (.int ((exprDataHasFVar d).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u64_shrWrap d 40 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_and (d >>> 40) 1 (by ir_opnd) (by ir_opnd) ?_
  refine wp_cast_u64_to_u32 ((d >>> 40) &&& 1) (by ir_opnd) ?_
  simp [exprDataHasFVar]

theorem expr_data_has_expr_mvar_spec {W : World} {m : Mem} (d : UInt64) :
    Spec W wcheck wcheck.at.expr_bits.expr_data_has_expr_mvar [.int (d.toNat : Int)] m
      fun v n => v = some (.int ((exprDataHasExprMVar d).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u64_shrWrap d 41 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_and (d >>> 41) 1 (by ir_opnd) (by ir_opnd) ?_
  refine wp_cast_u64_to_u32 ((d >>> 41) &&& 1) (by ir_opnd) ?_
  simp [exprDataHasExprMVar]

theorem expr_data_has_level_mvar_spec {W : World} {m : Mem} (d : UInt64) :
    Spec W wcheck wcheck.at.expr_bits.expr_data_has_level_mvar [.int (d.toNat : Int)] m
      fun v n => v = some (.int ((exprDataHasLevelMVar d).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u64_shrWrap d 42 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_and (d >>> 42) 1 (by ir_opnd) (by ir_opnd) ?_
  refine wp_cast_u64_to_u32 ((d >>> 42) &&& 1) (by ir_opnd) ?_
  simp [exprDataHasLevelMVar]

theorem expr_data_has_level_param_spec {W : World} {m : Mem} (d : UInt64) :
    Spec W wcheck wcheck.at.expr_bits.expr_data_has_level_param [.int (d.toNat : Int)] m
      fun v n => v = some (.int ((exprDataHasLevelParam d).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u64_shrWrap d 43 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_and (d >>> 43) 1 (by ir_opnd) (by ir_opnd) ?_
  refine wp_cast_u64_to_u32 ((d >>> 43) &&& 1) (by ir_opnd) ?_
  simp [exprDataHasLevelParam]

theorem mix_hash32_spec {W : World} {m : Mem} (h k : UInt32) :
    Spec W wcheck wcheck.at.expr_bits.mix_hash32 [.int (h.toNat : Int), .int (k.toNat : Int)] m
      fun v n => v = some (.int ((leanMixHash32 h k).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  let k0 : UInt32 := k * 0xcc9e2d51
  let k1 : UInt32 := k0 ^^^ (k0 >>> 15)
  let k2 : UInt32 := k1 * 0x1b873593
  let x0 : UInt32 := h ^^^ k2
  let x1 : UInt32 := (x0 >>> 19) ||| (x0 <<< 13)
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u32_mulWrap k 0xcc9e2d51 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_shrWrap k0 15 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_xor k0 (k0 >>> 15) (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_mulWrap k1 0x1b873593 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_xor h k2 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_shrWrap x0 19 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_shlWrap x0 13 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_or (x0 >>> 19) (x0 <<< 13) (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_mulWrap x1 5 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_addWrap (x1 * 5) 0xe6546b64 (by ir_opnd) (by ir_opnd) ?_
  have hor : x1 = (x0 <<< 13) ||| (x0 >>> 19) := UInt32.or_comm _ _
  simp [leanMixHash32, k0, k1, k2, x0, hor]

theorem pack_expr_data_spec {W : World} {m : Mem} (hash bvarRange approxDepth : UInt32)
    (hasFVar hasExprMVar hasLevelMVar hasLevelParam : Bool) :
    Spec W wcheck wcheck.at.expr_bits.pack_expr_data
      [.int (hash.toNat : Int), .int (bvarRange.toNat : Int), .int (approxDepth.toNat : Int),
        .bool hasFVar, .bool hasExprMVar, .bool hasLevelMVar, .bool hasLevelParam] m
      fun v n => v = some (.int ((packExprData hash bvarRange approxDepth hasFVar hasExprMVar hasLevelMVar hasLevelParam).toNat : Int))
        ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 13 ?_
  let bs := ((Fn.body wcheck.expr_bits.pack_expr_data).getD #[]).toList
  let Q : Post := fun v n =>
    v = some (.int ((packExprData hash bvarRange approxDepth hasFVar hasExprMVar hasLevelMVar hasLevelParam).toNat : Int)) ∧ n = m
  let d : UInt32 := if approxDepth < 255 then approxDepth else 255
  let r : UInt32 := if bvarRange < 0xFFFFF then bvarRange else 0xFFFFF
  let f0 : UInt64 := if hasFVar then (1 : UInt64) <<< 40 else 0
  let f1 : UInt64 := if hasExprMVar then (1 : UInt64) <<< 41 else 0
  let f2 : UInt64 := if hasLevelMVar then (1 : UInt64) <<< 42 else 0
  let f3 : UInt64 := if hasLevelParam then (1 : UInt64) <<< 43 else 0
  -- From the last join to the first: what each needs to know of the names
  have h18 : ∀ {k : Nat} (e : Names), e.val 0 = .int (hash.toNat : Int) → e.val 8 = .int (d.toNat : Int) →
      e.val 10 = .int (r.toNat : Int) → e.val 12 = .int (f0.toNat : Int) → e.val 14 = .int (f1.toNat : Int) →
      e.val 16 = .int (f2.toNat : Int) →
      wpBlock W.toFixed wcheck.tables (Callee W wcheck) Q bs (k + 1) 18 [.int (f3.toNat : Int)] e m := by
    intro k e e0 e8 e10 e12 e14 e16
    let x1 : UInt64 := hash.toUInt64 ||| (d.toUInt64 <<< 32)
    refine wpBlock_step_open (b := 18) rfl ?_
    simp only [wcheck_bind_cons, wcheck_bind_nil]
    refine wp_cast_u32_to_u64 hash (by ir_look) ?_
    refine wp_cast_u32_to_u64 d (by ir_look) ?_
    refine wp_u64_shlWrap d.toUInt64 32 (by ir_look) (by ir_look) ?_
    refine wp_u64_or hash.toUInt64 (d.toUInt64 <<< 32) (by ir_look) (by ir_look) ?_
    refine wp_u64_or x1 f0 (by ir_look) (by ir_look) ?_
    refine wp_u64_or (x1 ||| f0) f1 (by ir_look) (by ir_look) ?_
    refine wp_u64_or (x1 ||| f0 ||| f1) f2 (by ir_look) (by ir_look) ?_
    refine wp_u64_or (x1 ||| f0 ||| f1 ||| f2) f3 (by ir_look) (by ir_look) ?_
    refine wp_cast_u32_to_u64 r (by ir_look) ?_
    refine wp_u64_shlWrap r.toUInt64 44 (by ir_look) (by ir_look) ?_
    refine wp_u64_or (x1 ||| f0 ||| f1 ||| f2 ||| f3) (r.toUInt64 <<< 44) (by ir_look) (by ir_look) ?_
    simp [Q, packExprData, x1, d, r, f0, f1, f2, f3]
  have h15 : ∀ {k : Nat} (e : Names), e.val 0 = .int (hash.toNat : Int) → e.val 6 = .bool hasLevelParam →
      e.val 8 = .int (d.toNat : Int) → e.val 10 = .int (r.toNat : Int) → e.val 12 = .int (f0.toNat : Int) →
      e.val 14 = .int (f1.toNat : Int) →
      wpBlock W.toFixed wcheck.tables (Callee W wcheck) Q bs (k + 3) 15 [.int (f2.toNat : Int)] e m := by
    intro k e e0 e6 e8 e10 e12 e14
    refine wpBlock_step_open (b := 15) rfl ?_
    simp only [wcheck_bind_cons, wcheck_bind_nil]
    refine wp_cbr_bool hasLevelParam (by ir_look) (fun hb => ?_) (fun hb => ?_)
    · have hf : f3 = (1 : UInt64) <<< 43 := by simp [f3, hb]
      refine wpBlock_step_open (b := 16) rfl ?_
      refine wp_u64_shlWrap 1 43 (by ir_look) (by ir_look) ?_
      refine wp_end_br1 (v := .int (f3.toNat : Int)) (by rw [hf]; ir_look) ?_
      exact h18 _ (by ir_look) (by ir_look) (by ir_look) (by ir_look) (by ir_look) (by ir_look)
    · have hf : f3 = 0 := by simp [f3, hb]
      refine wpBlock_step_open (b := 17) rfl ?_
      refine wp_end_br1 (v := .int (f3.toNat : Int)) (by rw [hf]; ir_look) ?_
      exact h18 _ (by ir_look) (by ir_look) (by ir_look) (by ir_look) (by ir_look) (by ir_look)
  have h12 : ∀ {k : Nat} (e : Names), e.val 0 = .int (hash.toNat : Int) → e.val 5 = .bool hasLevelMVar →
      e.val 6 = .bool hasLevelParam → e.val 8 = .int (d.toNat : Int) → e.val 10 = .int (r.toNat : Int) →
      e.val 12 = .int (f0.toNat : Int) →
      wpBlock W.toFixed wcheck.tables (Callee W wcheck) Q bs (k + 5) 12 [.int (f1.toNat : Int)] e m := by
    intro k e e0 e5 e6 e8 e10 e12
    refine wpBlock_step_open (b := 12) rfl ?_
    simp only [wcheck_bind_cons, wcheck_bind_nil]
    refine wp_cbr_bool hasLevelMVar (by ir_look) (fun hb => ?_) (fun hb => ?_)
    · have hf : f2 = (1 : UInt64) <<< 42 := by simp [f2, hb]
      refine wpBlock_step_open (b := 13) rfl ?_
      refine wp_u64_shlWrap 1 42 (by ir_look) (by ir_look) ?_
      refine wp_end_br1 (v := .int (f2.toNat : Int)) (by rw [hf]; ir_look) ?_
      exact h15 _ (by ir_look) (by ir_look) (by ir_look) (by ir_look) (by ir_look) (by ir_look)
    · have hf : f2 = 0 := by simp [f2, hb]
      refine wpBlock_step_open (b := 14) rfl ?_
      refine wp_end_br1 (v := .int (f2.toNat : Int)) (by rw [hf]; ir_look) ?_
      exact h15 _ (by ir_look) (by ir_look) (by ir_look) (by ir_look) (by ir_look) (by ir_look)
  have h9 : ∀ {k : Nat} (e : Names), e.val 0 = .int (hash.toNat : Int) → e.val 4 = .bool hasExprMVar →
      e.val 5 = .bool hasLevelMVar → e.val 6 = .bool hasLevelParam → e.val 8 = .int (d.toNat : Int) →
      e.val 10 = .int (r.toNat : Int) →
      wpBlock W.toFixed wcheck.tables (Callee W wcheck) Q bs (k + 7) 9 [.int (f0.toNat : Int)] e m := by
    intro k e e0 e4 e5 e6 e8 e10
    refine wpBlock_step_open (b := 9) rfl ?_
    simp only [wcheck_bind_cons, wcheck_bind_nil]
    refine wp_cbr_bool hasExprMVar (by ir_look) (fun hb => ?_) (fun hb => ?_)
    · have hf : f1 = (1 : UInt64) <<< 41 := by simp [f1, hb]
      refine wpBlock_step_open (b := 10) rfl ?_
      refine wp_u64_shlWrap 1 41 (by ir_look) (by ir_look) ?_
      refine wp_end_br1 (v := .int (f1.toNat : Int)) (by rw [hf]; ir_look) ?_
      exact h12 _ (by ir_look) (by ir_look) (by ir_look) (by ir_look) (by ir_look) (by ir_look)
    · have hf : f1 = 0 := by simp [f1, hb]
      refine wpBlock_step_open (b := 11) rfl ?_
      refine wp_end_br1 (v := .int (f1.toNat : Int)) (by rw [hf]; ir_look) ?_
      exact h12 _ (by ir_look) (by ir_look) (by ir_look) (by ir_look) (by ir_look) (by ir_look)
  have h6 : ∀ {k : Nat} (e : Names), e.val 0 = .int (hash.toNat : Int) → e.val 3 = .bool hasFVar →
      e.val 4 = .bool hasExprMVar → e.val 5 = .bool hasLevelMVar → e.val 6 = .bool hasLevelParam →
      e.val 8 = .int (d.toNat : Int) →
      wpBlock W.toFixed wcheck.tables (Callee W wcheck) Q bs (k + 9) 6 [.int (r.toNat : Int)] e m := by
    intro k e e0 e3 e4 e5 e6 e8
    refine wpBlock_step_open (b := 6) rfl ?_
    simp only [wcheck_bind_cons, wcheck_bind_nil]
    refine wp_cbr_bool hasFVar (by ir_look) (fun hb => ?_) (fun hb => ?_)
    · have hf : f0 = (1 : UInt64) <<< 40 := by simp [f0, hb]
      refine wpBlock_step_open (b := 7) rfl ?_
      refine wp_u64_shlWrap 1 40 (by ir_look) (by ir_look) ?_
      refine wp_end_br1 (v := .int (f0.toNat : Int)) (by rw [hf]; ir_look) ?_
      exact h9 _ (by ir_look) (by ir_look) (by ir_look) (by ir_look) (by ir_look) (by ir_look)
    · have hf : f0 = 0 := by simp [f0, hb]
      refine wpBlock_step_open (b := 8) rfl ?_
      refine wp_end_br1 (v := .int (f0.toNat : Int)) (by rw [hf]; ir_look) ?_
      exact h9 _ (by ir_look) (by ir_look) (by ir_look) (by ir_look) (by ir_look) (by ir_look)
  have h3 : ∀ {k : Nat} (e : Names), e.val 0 = .int (hash.toNat : Int) → e.val 1 = .int (bvarRange.toNat : Int) →
      e.val 3 = .bool hasFVar → e.val 4 = .bool hasExprMVar → e.val 5 = .bool hasLevelMVar → e.val 6 = .bool hasLevelParam →
      wpBlock W.toFixed wcheck.tables (Callee W wcheck) Q bs (k + 11) 3 [.int (d.toNat : Int)] e m := by
    intro k e e0 e1 e3 e4 e5 e6
    refine wpBlock_step_open (b := 3) rfl ?_
    simp only [wcheck_bind_cons, wcheck_bind_nil]
    refine wp_u32_lt bvarRange 0xFFFFF (by ir_look) (by ir_look) ?_
    refine wp_cbr_bool (decide (bvarRange < 0xFFFFF)) (by ir_look) (fun hb => ?_) (fun hb => ?_)
    · have hr : r = bvarRange := by simp [r, of_decide_eq_true hb]
      refine wpBlock_step_open (b := 4) rfl ?_
      refine wp_end_br1 (v := .int (r.toNat : Int)) (by rw [hr]; ir_look) ?_
      exact h6 _ (by ir_look) (by ir_look) (by ir_look) (by ir_look) (by ir_look) (by ir_look)
    · have hr : r = 0xFFFFF := by simp [r, of_decide_eq_false hb]
      refine wpBlock_step_open (b := 5) rfl ?_
      refine wp_end_br1 (v := .int (r.toNat : Int)) (by rw [hr]; ir_look) ?_
      exact h6 _ (by ir_look) (by ir_look) (by ir_look) (by ir_look) (by ir_look) (by ir_look)
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u32_lt approxDepth 255 (by ir_look) (by ir_look) ?_
  refine wp_cbr_bool (decide (approxDepth < 255)) (by ir_look) (fun hb => ?_) (fun hb => ?_)
  · have hd : d = approxDepth := by simp [d, of_decide_eq_true hb]
    refine wpBlock_step_open (b := 1) rfl ?_
    refine wp_end_br1 (v := .int (d.toNat : Int)) (by rw [hd]; ir_look) ?_
    exact h3 _ (by ir_look) (by ir_look) (by ir_look) (by ir_look) (by ir_look) (by ir_look)
  · have hd : d = 255 := by simp [d, of_decide_eq_false hb]
    refine wpBlock_step_open (b := 2) rfl ?_
    refine wp_end_br1 (v := .int (d.toNat : Int)) (by rw [hd]; ir_look) ?_
    exact h3 _ (by ir_look) (by ir_look) (by ir_look) (by ir_look) (by ir_look) (by ir_look)

-- The word says what was put in: each reader of `expr_bits` gives its field back
theorem or_mul_pow (a x k : Nat) (h : a < 2 ^ k) : a ||| x * 2 ^ k = a + x * 2 ^ k := by
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt h, Nat.add_comm]

theorem packExprData_toNat (hash bvarRange approxDepth : UInt32) (hasFVar hasExprMVar hasLevelMVar hasLevelParam : Bool) :
    (packExprData hash bvarRange approxDepth hasFVar hasExprMVar hasLevelMVar hasLevelParam).toNat =
      hash.toNat + min approxDepth.toNat 255 * 2 ^ 32 + hasFVar.toNat * 2 ^ 40 + hasExprMVar.toNat * 2 ^ 41
        + hasLevelMVar.toNat * 2 ^ 42 + hasLevelParam.toNat * 2 ^ 43 + min bvarRange.toNat 0xFFFFF * 2 ^ 44 := by
  have hh := hash.toNat_lt
  have hd : (if approxDepth < 255 then approxDepth else 255 : UInt32).toNat = min approxDepth.toNat 255 := by
    split <;> rename_i h <;> rw [UInt32.lt_iff_toNat_lt] at h
    · exact (Nat.min_eq_left (Nat.le_of_lt h)).symm
    · exact (Nat.min_eq_right (Nat.le_of_not_lt h)).symm
  have hr : (if bvarRange < 0xFFFFF then bvarRange else 0xFFFFF : UInt32).toNat = min bvarRange.toNat 0xFFFFF := by
    split <;> rename_i h <;> rw [UInt32.lt_iff_toNat_lt] at h
    · exact (Nat.min_eq_left (Nat.le_of_lt h)).symm
    · exact (Nat.min_eq_right (Nat.le_of_not_lt h)).symm
  have h0 : (if hasFVar then (1 : UInt64) <<< 40 else 0).toNat = hasFVar.toNat * 2 ^ 40 := by cases hasFVar <;> rfl
  have h1 : (if hasExprMVar then (1 : UInt64) <<< 41 else 0).toNat = hasExprMVar.toNat * 2 ^ 41 := by cases hasExprMVar <;> rfl
  have h2 : (if hasLevelMVar then (1 : UInt64) <<< 42 else 0).toNat = hasLevelMVar.toNat * 2 ^ 42 := by cases hasLevelMVar <;> rfl
  have h3 : (if hasLevelParam then (1 : UInt64) <<< 43 else 0).toNat = hasLevelParam.toNat * 2 ^ 43 := by cases hasLevelParam <;> rfl
  have b0 := Bool.toNat_le hasFVar
  have b1 := Bool.toNat_le hasExprMVar
  have b2 := Bool.toNat_le hasLevelMVar
  have b3 := Bool.toNat_le hasLevelParam
  have bd : min approxDepth.toNat 255 ≤ 255 := Nat.min_le_right _ _
  have br : min bvarRange.toNat 0xFFFFF ≤ 0xFFFFF := Nat.min_le_right _ _
  have sd : min approxDepth.toNat 255 <<< 32 % 2 ^ 64 = min approxDepth.toNat 255 * 2 ^ 32 := by
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have sr : min bvarRange.toNat 0xFFFFF <<< 44 % 2 ^ 64 = min bvarRange.toNat 0xFFFFF * 2 ^ 44 := by
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  unfold packExprData
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, hd, hr, h0, h1, h2, h3]
  show hash.toNat ||| min approxDepth.toNat 255 <<< 32 % 2 ^ 64 ||| _ ||| _ ||| _ ||| _ ||| min bvarRange.toNat 0xFFFFF <<< 44 % 2 ^ 64 = _
  rw [sd, sr, or_mul_pow _ _ 32 (by omega), or_mul_pow _ _ 40 (by omega), or_mul_pow _ _ 41 (by omega),
    or_mul_pow _ _ 42 (by omega), or_mul_pow _ _ 43 (by omega), or_mul_pow _ _ 44 (by omega)]

theorem shr_and_toNat (d : UInt64) (s w : Nat) (mask : UInt64) (hs : s < 64) (hw : w ≤ 32) (hm : mask.toNat = 2 ^ w - 1) :
    ((d >>> UInt64.ofNat s) &&& mask).toUInt32.toNat = d.toNat / 2 ^ s % 2 ^ w := by
  have h1 : (UInt64.ofNat s).toNat % 64 = s := by rw [UInt64.toNat_ofNat']; omega
  have h2 : 2 ^ w ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hw
  have h3 : d.toNat / 2 ^ s % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
  rw [UInt64.toNat_toUInt32, UInt64.toNat_and, UInt64.toNat_shiftRight, h1, hm, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h3 h2)]

theorem packExprData_fields (hash bvarRange approxDepth : UInt32) (hasFVar hasExprMVar hasLevelMVar hasLevelParam : Bool) :
    let d := packExprData hash bvarRange approxDepth hasFVar hasExprMVar hasLevelMVar hasLevelParam
    d.toUInt32 = hash ∧
      (exprDataApproxDepth d).toNat = min approxDepth.toNat 255 ∧
      (exprDataHasFVar d).toNat = hasFVar.toNat ∧
      (exprDataHasExprMVar d).toNat = hasExprMVar.toNat ∧
      (exprDataHasLevelMVar d).toNat = hasLevelMVar.toNat ∧
      (exprDataHasLevelParam d).toNat = hasLevelParam.toNat ∧
      (exprDataLooseBVarRange d).toNat = min bvarRange.toNat 0xFFFFF := by
  intro d
  have hn : d.toNat = _ := packExprData_toNat hash bvarRange approxDepth hasFVar hasExprMVar hasLevelMVar hasLevelParam
  have hh := hash.toNat_lt
  have b0 := Bool.toNat_le hasFVar
  have b1 := Bool.toNat_le hasExprMVar
  have b2 := Bool.toNat_le hasLevelMVar
  have b3 := Bool.toNat_le hasLevelParam
  have bd : min approxDepth.toNat 255 ≤ 255 := Nat.min_le_right _ _
  have br : min bvarRange.toNat 0xFFFFF ≤ 0xFFFFF := Nat.min_le_right _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply UInt32.toNat_inj.mp
    rw [UInt64.toNat_toUInt32, hn]; omega
  · refine (shr_and_toNat d 32 8 0xFF (by decide) (by decide) rfl).trans ?_
    rw [hn]; omega
  · refine (shr_and_toNat d 40 1 1 (by decide) (by decide) rfl).trans ?_
    rw [hn]; omega
  · refine (shr_and_toNat d 41 1 1 (by decide) (by decide) rfl).trans ?_
    rw [hn]; omega
  · refine (shr_and_toNat d 42 1 1 (by decide) (by decide) rfl).trans ?_
    rw [hn]; omega
  · refine (shr_and_toNat d 43 1 1 (by decide) (by decide) rfl).trans ?_
    rw [hn]; omega
  · have h44 : ((44 : UInt64).toNat % 64) = 44 := rfl
    unfold exprDataLooseBVarRange
    rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, h44, Nat.shiftRight_eq_div_pow, hn]; omega

end ExprDataProofs
