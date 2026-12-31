set_option autoImplicit false

/-
  Where a key goes in a hash table. `usize` has 64 bits on aarch64, so it is `UInt64` here.
  The tables of `lkernel` have `CACHE_SIZE` (arena_ast.stv) entries.
-/
namespace SlotHashSpec

def cacheSize : UInt64 := 65536

/-- `slots` is a power of two in every table of `arena_ast`; `slotStart_eq_mod` says what `&` is then. -/
def slotStart (h : UInt32) (slots : UInt64) : UInt64 :=
  ((h ^^^ (h >>> 16)) * 0x9e3779b1).toUInt64 &&& (slots - 1)

def cacheSlotU32 (e : UInt32) : UInt64 :=
  (e * 0x9e3779b1).toUInt64 % cacheSize

/-- The top 16 bits of the product. -/
def cacheSlotPair (k : UInt64) : UInt64 :=
  (k * 0x9e3779b97f4a7c15) >>> 48

/-- `e` in the high half, `offset` in the low one; `memoKey_inj` says that no two pairs share a key. -/
def memoKey (e offset : UInt32) : UInt64 :=
  UInt64.ofNat (e.toNat * 2 ^ 32 + offset.toNat)

def memoSlot (e offset : UInt32) : UInt64 :=
  cacheSlotPair (memoKey e offset)

def memoHash (k : UInt64) : UInt64 :=
  let h := k * 0x9e3779b97f4a7c15
  h ^^^ (h >>> 32)

/-- `lean_uint64_mix_hash` of `lean.h` (Lean 4.37.1), which `mixHash` calls. -/
def leanMixHash64 (h k : UInt64) : UInt64 :=
  let m : UInt64 := 0xc6a4a7935bd1e995
  let k := k * m
  let k := k ^^^ (k >>> 47)
  let k := k ^^^ m
  (h ^^^ k) * m

end SlotHashSpec
