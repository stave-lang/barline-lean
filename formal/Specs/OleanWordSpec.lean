import Specs.LevelDataSpec

set_option autoImplicit false

/-
  A word of an `.olean` file is a pointer or, with the lowest bit set, a number in place: `lean_is_scalar`, `lean_unbox`
  and `lean_box` of `lean.h` (Lean 4.37.1).
-/
namespace OleanWordSpec

def isImm (w : UInt64) : Bool :=
  w.toNat % 2 == 1

def immVal (w : UInt64) : UInt64 :=
  UInt64.ofNat (w.toNat / 2)

/-- The highest bit of `v` has no room: `immVal_wImm` holds below 2^63. -/
def wImm (v : UInt64) : UInt64 :=
  UInt64.ofNat (v.toNat * 2 + 1)

/-- `Level.data` of `Level.zero`: the hash 2221, depth 0, no metavariable and no parameter. -/
def levelDataZero : UInt64 :=
  LevelDataSpec.levelMkData 2221 0 0 0

end OleanWordSpec
