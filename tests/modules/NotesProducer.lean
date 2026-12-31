-- What a module says about its constants besides their types: `NotesConsumer.lean` uses all of it.
namespace Notes

opaque f : Nat → Nat
axiom f_eq (n : Nat) : f n = n
@[simp] theorem f_simp (n : Nat) : f n = n := f_eq n

abbrev Pred' := Nat → Prop
protected def add (n : Nat) : Nat := n + 100

class Shape (α : Type) where
  area : α → Nat
  pos : ∀ a, 0 ≤ area a := by intros; omega

class Solid (α : Type) extends Shape α where
  vol : α → Nat

structure P where
  x : Nat
  y : Nat := 3

structure Q extends P where
  z : Nat
  same : z = z := by
    first
      | assumption
      | rfl

instance : Shape Nat := { area := fun n => n }
instance (priority := low) lowInst : Inhabited Q := ⟨{ x := 1, z := 1 }⟩

inductive Level | mk (n : Nat := 7) : Level

def g (n : Nat) : Nat := n
def withDefault (a : Nat) (k : Nat := a + 3) : Nat := a + k
theorem automatic (a b : Nat) (_ : a = a := by rfl) (_ : b = b := by simp) : a = a := rfl
-- Does not fit into one word: Lean keeps such numbers in another form
def large : Nat := 340282366920938463463374607431768211456123

section
attribute [local simp] g
instance : Solid Nat := { vol := fun n => n }
local instance hidden : Shape Bool := { area := fun _ => 1 }
end

end Notes

namespace Short
export Notes (g large)
end Short
namespace Empty
end Empty

macro "notes_done" : tactic => `(tactic| (simp; try omega))
theorem Nat.g_simp (n : Nat) : Notes.g n = n := rfl
attribute [simp] Nat.g_simp
