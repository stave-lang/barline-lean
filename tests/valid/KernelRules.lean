-- Declarations close to the kernel's soundness checks that must still be accepted.

universe u

-- One constructor with proof fields only: eliminates into data
structure Both (p q : Prop) : Prop where
  fst : p
  snd : q

theorem both_data {p q : Prop} (a : p) (b : q) :
    Both.rec (motive := fun _ => Nat) (fun _ _ => 7) (Both.mk a b) = 7 := rfl

theorem Both.swap {p q : Prop} (h : Both p q) : Both q p := Both.mk h.snd h.fst

-- No field: eliminates into data and reduces for every proof
inductive Triv : Prop where
  | intro : Triv

theorem triv_reduces (h : Triv) : Triv.rec (motive := fun _ => Nat) 5 h = 5 := rfl

-- Several constructors in `Prop`: eliminates into `Prop`
inductive Either (p q : Prop) : Prop where
  | inl : p → Either p q
  | inr : q → Either p q

theorem Either.swap {p q : Prop} (h : Either p q) : Either q p :=
  Either.rec (motive := fun _ => Either q p) (fun a => Either.inr a) (fun b => Either.inl b) h

-- Never `Prop`: eliminates into data
inductive Tree (α : Type u) : Type u where
  | leaf : Tree α
  | node : Tree α → α → Tree α → Tree α

-- A `partial def` is an opaque safe constant, so safe code may use it
partial def twice (n : Nat) : Nat := n + n

def useTwice (n : Nat) : Nat := twice n
