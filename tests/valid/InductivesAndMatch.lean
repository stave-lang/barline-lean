-- Cross-verification test: parameterized and recursive inductive types,
-- pattern matching, structural recursion, and propositional equality proofs.

universe u v

inductive MyList (α : Type u) : Type u where
  | nil : MyList α
  | cons : α → MyList α → MyList α

namespace MyList

def length {α : Type u} : MyList α → Nat
  | .nil => 0
  | .cons _ xs => length xs + 1

def append {α : Type u} : MyList α → MyList α → MyList α
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (append xs ys)

def map {α : Type u} {β : Type v} (f : α → β) : MyList α → MyList β
  | .nil => .nil
  | .cons x xs => .cons (f x) (map f xs)

theorem append_nil {α : Type u} (xs : MyList α) : append xs .nil = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [append, ih]

theorem nil_append {α : Type u} (xs : MyList α) : append .nil xs = xs := rfl

theorem length_cons {α : Type u} (x : α) (xs : MyList α) :
    length (.cons x xs) = length xs + 1 := rfl

theorem length_append {α : Type u} (xs ys : MyList α) :
    length (append xs ys) = length xs + length ys := by
  induction xs with
  | nil =>
    simp [append, length]
  | cons x xs ih =>
    simp [append, length, ih, Nat.add_right_comm]

theorem map_append {α : Type u} {β : Type v} (f : α → β) (xs ys : MyList α) :
    map f (append xs ys) = append (map f xs) (map f ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [append, map, ih]

end MyList

inductive Expr : Type where
  | lit : Nat → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr

namespace Expr

def eval : Expr → Nat
  | .lit n => n
  | .add a b => eval a + eval b
  | .mul a b => eval a * eval b

def simplify : Expr → Expr
  | .lit n => .lit n
  | .add a b =>
    match simplify a, simplify b with
    | .lit 0, b' => b'
    | a', .lit 0 => a'
    | a', b' => .add a' b'
  | .mul a b =>
    match simplify a, simplify b with
    | .lit 0, _ => .lit 0
    | _, .lit 0 => .lit 0
    | .lit 1, b' => b'
    | a', .lit 1 => a'
    | a', b' => .mul a' b'

theorem eval_simplify (e : Expr) : eval (simplify e) = eval e := by
  induction e with
  | lit n => rfl
  | add a b iha ihb =>
    simp only [simplify, eval]
    split <;> simp_all [eval]
  | mul a b iha ihb =>
    simp only [simplify, eval]
    split <;> simp_all [eval, ← iha, ← ihb]

def sampleExpr : Expr := .add (.mul (.lit 1) (.lit 6)) (.add (.lit 0) (.lit 4))

theorem sampleExpr_eval : eval sampleExpr = 10 := rfl

end Expr

#print axioms MyList.append_nil
#print axioms MyList.length_cons
#print axioms MyList.length_append
#print axioms MyList.map_append
#print axioms Expr.eval_simplify
