import NotesProducer
open Notes

example (n : Nat) : f n = n := by simp
example (n : Nat) : f n + 0 = n := by notes_done
example (n : Nat) : g n = n := by simp
example (p : Pred') (h : p 1) : p 1 := h
example : Shape.area (5 : Nat) = 5 := rfl
example : Solid.vol (5 : Nat) = 5 := rfl
example (α : Type) [Solid α] (a : α) : Nat := Shape.area a
instance : Shape Unit := { area := fun _ => 0 }

def q : Q := { x := 2, z := 4 }
example : q.y = 3 := rfl
example : q.x = 2 := rfl
example : (default : Q).z = 1 := rfl
example : Level := .mk
example : withDefault 1 = 5 := rfl
example : 1 = 1 := automatic 1 2
example : large % 1000 = 123 := rfl
example : Short.g 3 = 3 := rfl
open Empty
open Short in
example : large = Notes.large := rfl

#check @automatic
#check @Q.mk
#check @Level.mk
#check @withDefault
