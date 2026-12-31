-- Negative soundness test: non-strictly-positive inductive definition.

inductive Bad : Type where
  | mk : (Bad → Nat) → Bad
