-- Negative soundness test: `Sort u` may be `Prop`, so `Two` must not eliminate into data.

universe u

inductive Two : Sort u where
  | a : Two
  | b : Two

def pick (t : Two.{0}) : Nat :=
  Two.rec (motive := fun _ => Nat) 0 1 t

theorem same : Two.a.{0} = Two.b.{0} := rfl

theorem oops : 0 = 1 := congrArg pick same
