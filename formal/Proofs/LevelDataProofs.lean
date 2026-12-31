import Proofs.IrWp
import Specs.LevelDataSpec

set_option autoImplicit false

namespace LevelDataProofs

open Ir Ir.Code BarlineLeanProofs LevelDataSpec

theorem level_mk_data_spec {W : World} {m : Mem} (hash : UInt64) (depth hasMVar hasParam : UInt32) :
    Spec W wcheck wcheck.at.level_bits.level_mk_data
      [.int (hash.toNat : Int), .int (depth.toNat : Int), .int (hasMVar.toNat : Int), .int (hasParam.toNat : Int)] m
      fun v n => v = some (.int ((levelMkData hash depth hasMVar hasParam).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u64_and hash 0xFFFFFFFF rfl rfl ?_
  refine wp_u32_and hasMVar 1 (by ir_opnd) (by ir_opnd) ?_
  refine wp_cast_u32_to_u64 (hasMVar &&& 1) (by ir_opnd) ?_
  refine wp_u64_shlWrap ((hasMVar &&& 1).toUInt64) 32 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_and hasParam 1 (by ir_opnd) (by ir_opnd) ?_
  refine wp_cast_u32_to_u64 (hasParam &&& 1) (by ir_opnd) ?_
  refine wp_u64_shlWrap ((hasParam &&& 1).toUInt64) 33 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_and depth 0xFFFFFF (by ir_opnd) (by ir_opnd) ?_
  refine wp_cast_u32_to_u64 (depth &&& 0xFFFFFF) (by ir_opnd) ?_
  refine wp_u64_shlWrap ((depth &&& 0xFFFFFF).toUInt64) 40 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_or (hash &&& (0xFFFFFFFF : UInt64)) ((hasMVar &&& 1).toUInt64 <<< 32) (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_or ((hash &&& (0xFFFFFFFF : UInt64)) ||| ((hasMVar &&& 1).toUInt64 <<< 32)) ((hasParam &&& 1).toUInt64 <<< 33) (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_or (((hash &&& (0xFFFFFFFF : UInt64)) ||| ((hasMVar &&& 1).toUInt64 <<< 32)) ||| ((hasParam &&& 1).toUInt64 <<< 33)) ((depth &&& 0xFFFFFF).toUInt64 <<< 40) (by ir_opnd) (by ir_opnd) ?_
  simp [levelMkData]

theorem level_data_hash_spec {W : World} {m : Mem} (d : UInt64) :
    Spec W wcheck wcheck.at.level_bits.level_data_hash [.int (d.toNat : Int)] m
      fun v n => v = some (.int ((levelDataHash d).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_cast_u64_to_u32 d (by ir_opnd) ?_
  refine wp_cast_u32_to_u64 d.toUInt32 (by ir_opnd) ?_
  have heq : d.toUInt32.toUInt64 = levelDataHash d := by
    apply UInt64.toNat_inj.mp
    rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]
    unfold levelDataHash
    rw [UInt64.toNat_and]
    change d.toNat % 4294967296 = d.toNat &&& (2 ^ 32 - 1)
    exact (Nat.and_two_pow_sub_one_eq_mod d.toNat 32).symm
  simp [heq]

theorem level_data_depth_spec {W : World} {m : Mem} (d : UInt64) :
    Spec W wcheck wcheck.at.level_bits.level_data_depth [.int (d.toNat : Int)] m
      fun v n => v = some (.int ((levelDataDepth d).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u64_shrWrap d 40 (by ir_opnd) (by ir_opnd) ?_
  simp [levelDataDepth]

theorem level_data_has_mvar_spec {W : World} {m : Mem} (d : UInt64) :
    Spec W wcheck wcheck.at.level_bits.level_data_has_mvar [.int (d.toNat : Int)] m
      fun v n => v = some (.int ((levelDataHasMVar d).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u64_shrWrap d 32 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_and (d >>> 32) 1 (by ir_opnd) (by ir_opnd) ?_
  refine wp_cast_u64_to_u32 ((d >>> 32) &&& 1) (by ir_opnd) ?_
  simp [levelDataHasMVar]

theorem level_data_has_param_spec {W : World} {m : Mem} (d : UInt64) :
    Spec W wcheck wcheck.at.level_bits.level_data_has_param [.int (d.toNat : Int)] m
      fun v n => v = some (.int ((levelDataHasParam d).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u64_shrWrap d 33 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_and (d >>> 33) 1 (by ir_opnd) (by ir_opnd) ?_
  refine wp_cast_u64_to_u32 ((d >>> 33) &&& 1) (by ir_opnd) ?_
  simp [levelDataHasParam]

end LevelDataProofs
