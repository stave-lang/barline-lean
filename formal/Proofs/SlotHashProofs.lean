import Proofs.IrTrap
import Specs.SlotHashSpec

set_option autoImplicit false

namespace SlotHashProofs

open Ir Ir.Code BarlineLeanProofs SlotHashSpec

-- What the specs say, without the program
theorem slotStart_lt (h : UInt32) (slots : UInt64) (h0 : slots ≠ 0) : slotStart h slots < slots := by
  have hn : slots.toNat ≠ 0 := fun hz => h0 (UInt64.toNat_inj.mp hz)
  have h1 : (1 : UInt64) ≤ slots := UInt64.le_iff_toNat_le.mpr (show 1 ≤ slots.toNat by omega)
  have h2 : (slots - 1).toNat = slots.toNat - 1 := UInt64.toNat_sub_of_le slots 1 h1
  rw [UInt64.lt_iff_toNat_lt]
  unfold slotStart
  rw [UInt64.toNat_and, h2]
  have := Nat.and_le_right (n := ((h ^^^ (h >>> 16)) * 0x9e3779b1).toUInt64.toNat) (m := slots.toNat - 1)
  omega

theorem slotStart_eq_mod (h : UInt32) (slots : UInt64) (k : Nat) (hk : slots.toNat = 2 ^ k) :
    (slotStart h slots).toNat = ((h ^^^ (h >>> 16)) * 0x9e3779b1).toNat % slots.toNat := by
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  have h1 : (1 : UInt64) ≤ slots := UInt64.le_iff_toNat_le.mpr (show 1 ≤ slots.toNat by omega)
  have h2 : (slots - 1).toNat = slots.toNat - 1 := UInt64.toNat_sub_of_le slots 1 h1
  unfold slotStart
  rw [UInt64.toNat_and, h2, hk, Nat.and_two_pow_sub_one_eq_mod, UInt32.toNat_toUInt64]

theorem cacheSlotU32_lt (e : UInt32) : cacheSlotU32 e < cacheSize := by
  rw [UInt64.lt_iff_toNat_lt]
  unfold cacheSlotU32
  rw [UInt64.toNat_mod]
  exact Nat.mod_lt _ (by decide)

theorem cacheSlotPair_lt (k : UInt64) : cacheSlotPair k < cacheSize := by
  rw [UInt64.lt_iff_toNat_lt]
  unfold cacheSlotPair
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have := (k * 0x9e3779b97f4a7c15).toNat_lt
  show (k * 0x9e3779b97f4a7c15).toNat / 2 ^ 48 < 65536
  omega

theorem memoKey_toNat (e offset : UInt32) : (memoKey e offset).toNat = e.toNat * 2 ^ 32 + offset.toNat := by
  have := e.toNat_lt
  have := offset.toNat_lt
  unfold memoKey
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- The memo of `lkernel` compares keys and nothing else, so two pairs must never share one. -/
theorem memoKey_inj (e e' offset offset' : UInt32) (h : memoKey e offset = memoKey e' offset') : e = e' ∧ offset = offset' := by
  have h' := congrArg UInt64.toNat h
  rw [memoKey_toNat, memoKey_toNat] at h'
  have := offset.toNat_lt
  have := offset'.toNat_lt
  exact ⟨UInt32.toNat_inj.mp (by omega), UInt32.toNat_inj.mp (by omega)⟩

-- What the program does
/-- With no slots at all see `slot_start_traps`. -/
theorem slot_start_spec {W : World} {m : Mem} (h : UInt32) (slots : UInt64) (h0 : slots ≠ 0) :
    Spec W wcheck wcheck.at.arena_ast.slot_start [.int (h.toNat : Int), .int (slots.toNat : Int)] m
      fun v n => v = some (.int ((slotStart h slots).toNat : Int)) ∧ slotStart h slots < slots ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  have hn : slots.toNat ≠ 0 := fun hz => h0 (UInt64.toNat_inj.mp hz)
  have h1 : (1 : UInt64) ≤ slots := UInt64.le_iff_toNat_le.mpr (show 1 ≤ slots.toNat by omega)
  let x : UInt32 := (h ^^^ (h >>> 16)) * 0x9e3779b1
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u32_shrWrap h 16 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_xor h (h >>> 16) (by ir_opnd) (by ir_opnd) ?_
  refine wp_u32_mulWrap (h ^^^ (h >>> 16)) 0x9e3779b1 (by ir_opnd) (by ir_opnd) ?_
  refine wp_cast_u32_to_usize x (by ir_opnd) ?_
  refine wp_usize_sub slots 1 h1 (by ir_opnd) (by ir_opnd) ?_
  refine wp_usize_and x.toUInt64 (slots - 1) (by ir_opnd) (by ir_opnd) ?_
  exact ⟨by simp [slotStart, x], slotStart_lt h slots h0, rfl⟩

/-- Without slots `slots - 1` does not fit into a `usize`: the function traps and returns nothing. -/
theorem slot_start_traps {W : World} {m : Mem} (h : UInt32) (c : Choice) (s : State)
    (hs : start wcheck c wcheck.at.arena_ast.slot_start [.int (h.toNat : Int), .int 0] m = some s) :
    Traps W .overflow s := by
  refine traps_start rfl rfl rfl (by simp) (fun fr k ha => ?_) c s hs
  refine traps_inst ha rfl rfl (by decide) (fun fill => rfl) (fun fr ha => ?_)
  refine traps_inst ha rfl rfl (by decide) (fun fill => rfl) (fun fr ha => ?_)
  refine traps_inst ha rfl rfl (by decide) (fun fill => rfl) (fun fr ha => ?_)
  refine traps_inst ha rfl rfl (by decide) (fun fill => rfl) (fun fr ha => ?_)
  exact traps_here ha rfl rfl (by decide) (fun fill => rfl)

theorem and_cache_mask (x : UInt64) : x &&& 65535 = x % cacheSize := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_mod]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 16

theorem cache_slot_u32_spec {W : World} {m : Mem} (e : UInt32) :
    Spec W wcheck wcheck.at.lkernel.cache_slot_u32 [.int (e.toNat : Int)] m
      fun v n => v = some (.int ((cacheSlotU32 e).toNat : Int)) ∧ cacheSlotU32 e < cacheSize ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u32_mulWrap e 0x9e3779b1 (by ir_opnd) (by ir_opnd) ?_
  refine wp_cast_u32_to_usize (e * 0x9e3779b1) (by ir_opnd) ?_
  refine wp_usize_and (e * 0x9e3779b1).toUInt64 65535 (by ir_opnd) (by ir_opnd) ?_
  rw [and_cache_mask]
  exact ⟨by simp [cacheSlotU32], cacheSlotU32_lt e, rfl⟩

theorem cache_slot_pair_spec {W : World} {m : Mem} (k : UInt64) :
    Spec W wcheck wcheck.at.lkernel.cache_slot_pair [.int (k.toNat : Int)] m
      fun v n => v = some (.int ((cacheSlotPair k).toNat : Int)) ∧ cacheSlotPair k < cacheSize ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u64_mulWrap k 0x9e3779b97f4a7c15 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_shrWrap (k * 0x9e3779b97f4a7c15) 48 (by ir_opnd) (by ir_opnd) ?_
  refine wp_cast_u64_to_usize ((k * 0x9e3779b97f4a7c15) >>> 48) (by ir_opnd) ?_
  refine wp_usize_and ((k * 0x9e3779b97f4a7c15) >>> 48) 65535 (by ir_opnd) (by ir_opnd) ?_
  have heq : ((k * 0x9e3779b97f4a7c15) >>> 48) &&& 65535 = cacheSlotPair k := by
    rw [and_cache_mask]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mod]
    exact Nat.mod_eq_of_lt (UInt64.lt_iff_toNat_lt.mp (cacheSlotPair_lt k))
  rw [heq]
  exact ⟨by simp, cacheSlotPair_lt k, rfl⟩

theorem memoKey_eq_or (e offset : UInt32) : (e.toUInt64 <<< 32) ||| offset.toUInt64 = memoKey e offset := by
  have h1 := e.toNat_lt
  have h2 := offset.toNat_lt
  apply UInt64.toNat_inj.mp
  rw [memoKey_toNat, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64]
  show e.toNat <<< 32 % 2 ^ 64 ||| offset.toNat = _
  have h3 : e.toNat <<< 32 = 2 ^ 32 * e.toNat := by rw [Nat.shiftLeft_eq, Nat.mul_comm]
  rw [h3, Nat.mod_eq_of_lt (by omega), ← Nat.two_pow_add_eq_or_of_lt h2, Nat.mul_comm]

theorem memo_key_spec {W : World} {m : Mem} (e offset : UInt32) :
    Spec W wcheck wcheck.at.lkernel.memo_key [.int (e.toNat : Int), .int (offset.toNat : Int)] m
      fun v n => v = some (.int ((memoKey e offset).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_cast_u32_to_u64 e (by ir_opnd) ?_
  refine wp_u64_shlWrap e.toUInt64 32 (by ir_opnd) (by ir_opnd) ?_
  refine wp_cast_u32_to_u64 offset (by ir_opnd) ?_
  refine wp_u64_or (e.toUInt64 <<< 32) offset.toUInt64 (by ir_opnd) (by ir_opnd) ?_
  rw [memoKey_eq_or]
  simp

theorem memo_slot_spec {W : World} {m : Mem} (e offset : UInt32) :
    Spec W wcheck wcheck.at.lkernel.memo_slot [.int (e.toNat : Int), .int (offset.toNat : Int)] m
      fun v n => v = some (.int ((memoSlot e offset).toNat : Int)) ∧ memoSlot e offset < cacheSize ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  have hk : wcheck.lkernel.memo_key.head.fits wcheck.tables.types [.int (e.toNat : Int), .int (offset.toNat : Int)] (some 0) = true := by
    show ((IT.mk false 32).fits (e.toNat : Int) && ((IT.mk false 32).fits (offset.toNat : Int) && true)) && true = true
    rw [u32_fits, u32_fits]; rfl
  have hs : wcheck.lkernel.cache_slot_pair.head.fits wcheck.tables.types [.int ((memoKey e offset).toNat : Int)] (some 3) = true := by
    show ((IT.mk false 64).fits ((memoKey e offset).toNat : Int) && true) && true = true
    rw [u64_fits]; rfl
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_call (memo_key_spec e offset) rfl rfl (by ir_opnd) hk ?_
  refine wp_call ((cache_slot_pair_spec (memoKey e offset)).mono fun _ _ h => ⟨h.1, h.2.2⟩) rfl rfl (by ir_opnd) hs ?_
  exact ⟨by simp [memoSlot], cacheSlotPair_lt (memoKey e offset), rfl⟩

theorem memo_hash_spec {W : World} {m : Mem} (k : UInt64) :
    Spec W wcheck wcheck.at.olean_io.memo_hash [.int (k.toNat : Int)] m
      fun v n => v = some (.int ((memoHash k).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  let h : UInt64 := k * 0x9e3779b97f4a7c15
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_cast_usize_to_u64 k (by ir_opnd) ?_
  refine wp_u64_mulWrap k 0x9e3779b97f4a7c15 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_shrWrap h 32 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_xor h (h >>> 32) (by ir_opnd) (by ir_opnd) ?_
  refine wp_cast_u64_to_usize (h ^^^ (h >>> 32)) (by ir_opnd) ?_
  simp [memoHash, h]

theorem lean_mix_hash64_spec {W : World} {m : Mem} (h k : UInt64) :
    Spec W wcheck wcheck.at.bytes_util.lean_mix_hash64 [.int (h.toNat : Int), .int (k.toNat : Int)] m
      fun v n => v = some (.int ((leanMixHash64 h k).toNat : Int)) ∧ n = m := by
  refine of_wp_wcheck rfl rfl rfl 1 ?_
  let k0 : UInt64 := k * 0xc6a4a7935bd1e995
  let k1 : UInt64 := k0 ^^^ (k0 >>> 47)
  let k2 : UInt64 := k1 ^^^ 0xc6a4a7935bd1e995
  refine wpBlock_step_open (b := 0) rfl ?_
  simp only [wcheck_bind_cons, wcheck_bind_nil]
  refine wp_u64_mulWrap k 0xc6a4a7935bd1e995 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_shrWrap k0 47 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_xor k0 (k0 >>> 47) (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_xor k1 0xc6a4a7935bd1e995 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_xor h k2 (by ir_opnd) (by ir_opnd) ?_
  refine wp_u64_mulWrap (h ^^^ k2) 0xc6a4a7935bd1e995 (by ir_opnd) (by ir_opnd) ?_
  simp [leanMixHash64, k0, k1, k2]

end SlotHashProofs
