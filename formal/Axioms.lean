import Lean.Elab.Command
import Extracted
import Specs
import Proofs

open Lean

namespace Axioms

def allowed : List Name := [``propext, ``Quot.sound, ``Classical.choice]

def libraries : List Name := [`Extracted, `Specs, `Proofs]

def minTheoremFloor : Nat := 48

/-- One theorem for each extracted function. If one of them goes, the build stops here. -/
def proved : List Name := [
  ``LevelDataProofs.level_mk_data_spec, ``LevelDataProofs.level_data_hash_spec, ``LevelDataProofs.level_data_depth_spec,
  ``LevelDataProofs.level_data_has_mvar_spec, ``LevelDataProofs.level_data_has_param_spec,
  ``ExprDataProofs.expr_mk_app_data_spec, ``ExprDataProofs.expr_data_hash_spec, ``ExprDataProofs.expr_data_approx_depth_spec,
  ``ExprDataProofs.expr_data_loose_bvar_range_spec, ``ExprDataProofs.expr_data_has_fvar_spec,
  ``ExprDataProofs.expr_data_has_expr_mvar_spec, ``ExprDataProofs.expr_data_has_level_mvar_spec,
  ``ExprDataProofs.expr_data_has_level_param_spec, ``ExprDataProofs.mix_hash32_spec, ``ExprDataProofs.pack_expr_data_spec,
  ``BinderHashProofs.binder_info_hash_spec, ``BinderHashProofs.binder_is_explicit_spec,
  ``BinderHashProofs.binder_is_implicit_spec, ``BinderHashProofs.binder_is_strict_implicit_spec,
  ``BinderHashProofs.binder_is_inst_implicit_spec,
  ``Utf8ScalarProofs.rt_get_utf8_size_spec, ``Utf8ScalarProofs.char_utf8_size_spec, ``Utf8ScalarProofs.utf8_verify_2_spec,
  ``Utf8ScalarProofs.utf8_verify_3_spec, ``Utf8ScalarProofs.utf8_verify_4_spec,
  ``Utf8ScalarProofs.utf8_assemble_4_unchecked_spec,
  ``Sha256Proofs.rotr32_spec, ``Sha256Proofs.choose_spec, ``Sha256Proofs.majority_spec, ``Sha256Proofs.big_sigma0_spec,
  ``Sha256Proofs.big_sigma1_spec, ``Sha256Proofs.small_sigma0_spec, ``Sha256Proofs.small_sigma1_spec,
  ``SlotHashProofs.slot_start_spec, ``SlotHashProofs.cache_slot_u32_spec, ``SlotHashProofs.cache_slot_pair_spec,
  ``SlotHashProofs.memo_key_spec, ``SlotHashProofs.memo_slot_spec, ``SlotHashProofs.memo_hash_spec,
  ``SlotHashProofs.lean_mix_hash64_spec,
  ``ByteClassProofs.hex_lower_spec, ``ByteClassProofs.is_space_byte_spec, ``ByteClassProofs.is_ident_byte_spec,
  ``OleanWordProofs.is_imm_spec, ``OleanWordProofs.imm_val_spec, ``OleanWordProofs.w_imm_spec,
  ``OleanWordProofs.w_level_data_zero_spec,
  ``HintOrderProofs.hint_gt_spec]

structure Seen where
  names : NameSet := {}
  axioms : List Name := []
  hidden : List Name := []

def library (env : Environment) (c : Name) : Option Name := do
  let i ← env.getModuleIdxFor? c
  let m ← env.header.moduleNames[i.toNat]?
  let r := m.getRoot
  if r ∈ libraries then some r else none

def follow (env : Environment) : Nat → List Name → Seen → Seen
  | 0, _, s => { s with hidden := `fuel :: s.hidden }
  | _, [], s => s
  | n + 1, c :: cs, s =>
    if s.names.contains c then follow env n cs s
    else
      let s := { s with names := s.names.insert c }
      match env.find? c with
      | none => follow env n cs { s with hidden := c :: s.hidden }
      | some info =>
        let more := info.getUsedConstantsAsSet.toList
        let s := match info with
          | .axiomInfo _ => { s with axioms := c :: s.axioms }
          | .opaqueInfo _ => if (library env c).isSome then { s with hidden := c :: s.hidden } else s
          | _ => s
        follow env n (more ++ cs) s

def isTheorem : ConstantInfo → Bool
  | .thmInfo _ => true
  | _ => false

def isWritten (env : Environment) (c : Name) : Bool :=
  !c.isInternalDetail && !env.isProjectionFn c && (declRangeExt.find? (level := .server) env c).isSome

run_cmd
  let env ← getEnv
  let mut all : List Name := []
  let mut count : NameMap Nat := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if m.getRoot ∈ libraries then
      for info in d.constants do
        if isTheorem info then
          all := info.name :: all
          if isWritten env info.name then
            count := count.insert m.getRoot ((count.find? m.getRoot).getD 0 + 1)
  for c in proved do
    unless (env.find? c).any isTheorem do
      throwError "{c} is not a theorem"
  let s := follow env 10000000 all {}
  let bad := s.axioms.filter (· ∉ allowed)
  unless bad.isEmpty do
    throwError "axioms outside the allowed three: {bad}"
  unless s.hidden.isEmpty do
    throwError "theorems rest on opaque definitions: {s.hidden}"
  let total := libraries.foldl (fun n l => n + (count.find? l).getD 0) 0
  unless total ≥ minTheoremFloor do
    throwError "only {total} theorems were read (minimum floor: {minTheoremFloor})"
  logInfo m!"{libraries.map (fun l => (l, (count.find? l).getD 0))}, {total} in all, axioms {s.axioms}"

end Axioms
