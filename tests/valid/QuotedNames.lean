/-! Names with parts between French quotes, and alternatives that follow a `match` in the statement. -/

namespace A.«b c»
def «try» : Nat := 1
theorem «x.y» : «try» = 1 := rfl
example : «try» = 1 := «x.y»
end A.«b c»

theorem «x.y» : 2 = 2 := rfl
example : A.«b c».«try» = 1 := A.«b c».«x.y»
example : 2 = 2 := @«x.y»
example : A.«b c».«try» = 1 := @A.«b c».«x.y»
open A.«b c» in
example : «try» = 1 := by unfold «try»; rfl

structure Range where
  «from» : Nat
  «end» : Nat
def one : Range := { «from» := 1, «end» := 2 }
example : one.«from» = 1 := rfl
example (r : Range) : r.«end» = Range.«end» r := rfl

inductive Op | «try» | go (n : Nat)
def weight : Op → Nat | .«try» => 1 | .go n => n
def weight' (o : Op) : Nat := match o with
  | Op.«try» => 1
  | .go n => n
theorem weight_same : ∀ o, weight o = weight' o
  | .«try» => rfl
  | .go _ => rfl
theorem weight_le (o : Op) (h : ∀ n, o = .go n → n ≤ 5) : weight o ≤ 5 := by
  cases o with
  | «try» => decide
  | go n => exact h n rfl

example («h 1» : 1 = 2) : 1 = 2 := by exact «h 1»
example : 1 = 2 → 1 = 2 := by intro «h 1»; exact «h 1»
def «a b» (n : Nat) : Nat := n
example : «a b» 3 = 3 := by simp [«a b»]

-- The proof's own alternatives start further left than those of the `match`
theorem step_ok : ∀ n : Nat,
    match n with
    | 0 => True
    | k + 1 => k + 1 ≠ 0
  | 0 => trivial
  | k + 1 => Nat.succ_ne_zero k
theorem on_one_line : ∀ n : Nat, match n with | 0 => True | k + 1 => k + 1 ≠ 0
  | 0 => trivial
  | k + 1 => Nat.succ_ne_zero k
