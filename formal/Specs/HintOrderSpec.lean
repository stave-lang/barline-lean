set_option autoImplicit false

/-
  Which of two definitions the kernel unfolds first. A hint is a pair: its kind and, for a regular definition, its height.
  `hintGt_eq_lt` (Proofs/HintOrderProofs.lean) says that this is `Lean.ReducibilityHints.lt`.
-/
namespace HintOrderSpec

def hintOpaque : UInt32 := 0
def hintAbbrev : UInt32 := 1
def hintRegular : UInt32 := 2

/-- An abbreviation goes before all others, then a regular definition, the higher one first. -/
def hintGt (aKind aHeight bKind bHeight : UInt32) : Bool :=
  if aKind == hintAbbrev && bKind != hintAbbrev then true
  else if aKind != hintAbbrev && bKind == hintAbbrev then false
  else if aKind == hintRegular && bKind == hintRegular then decide (aHeight > bHeight)
  else aKind == hintRegular && bKind == hintOpaque

end HintOrderSpec
