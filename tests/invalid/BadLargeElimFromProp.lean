-- Negative soundness test: illegal large elimination from a non-subsingleton Prop.

inductive MyOrProp (p q : Prop) : Prop where
  | left : p → MyOrProp p q
  | right : q → MyOrProp p q

def badElim {p q : Prop} (h : MyOrProp p q) : Nat :=
  match h with
  | .left _ => 0
  | .right _ => 1
