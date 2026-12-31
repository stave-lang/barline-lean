-- Programs that barline once refused, or read in another way than Lean

-- Numerals have the type that is written next to them
example : (3 : Fin 2) = 1 := by decide
example : (5 : Fin 10) + 7 = 2 := by decide
example : (256 : UInt8) = 0 := by decide

-- `simp [b, h]`, where `h` mentions the `let` variable `b`
theorem letVariable (x : UInt32) (h : (x &&& 255 == 0) = true) : (x &&& 255 == 0) = true := by
  let b : UInt32 := x &&& 255
  have h0 : (b == 0) = true := h
  simp [b, h0]

-- What a failed search for an instance tried must not stay in the types
theorem keep {p : Prop} [Decidable p] {α : Type} {t e : α} (h : p) : ite p t e = t := ite_eq_left h

theorem rewriteRfl (a : BitVec 64) (x y : Option Nat) : (if a = a then x else y) = x := by
  rw [keep rfl]

-- An eliminator of a hypothesis
theorem descend {S : Type} {R : S → S → Prop} (hwf : WellFounded R) (P : S → Prop)
    (step : ∀ x, (∀ y, R y x → P y) → P x) : ∀ x, P x := by
  intro x
  induction x using hwf.induction with
  | h x ih => exact step x ih

-- Two alternatives with one proof
inductive Order | eq | ne | lt (n : Nat) | gt

def Order.size : Order → Nat | .eq => 1 | .ne => 1 | .lt n => n | .gt => 0

theorem size_self (o : Order) : o.size = o.size := by
  cases o with
  | lt n => dsimp only
  | eq | ne => rfl
  | gt => rfl

-- `fun` in the statement of a theorem by equations
theorem zipMap {α β γ : Type} (f : α → β) :
    ∀ (xs : List α) (ys : List γ), (xs.map f).zip ys = (xs.zip ys).map fun p => (f p.1, p.2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: xs, _ :: ys => by
    simp only [List.map_cons, List.zip_cons_cons, zipMap f xs ys]

-- `_root_` names the theorem, the statement is still read in `A.B`
namespace A.B
inductive Must : Nat → Prop | mk : Must 0
theorem _root_.A.G.of_must (h : ∀ c, c = 1 → Must c) : Must 1 := h 1 rfl
end A.B
