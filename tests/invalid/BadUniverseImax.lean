-- Negative soundness test: `Sort (imax u v)` does not fit into `Sort (imax (u+1) v)`.
-- At `u := 0`, `v := 2` this would put `Type 1` inside a type of `Type 1`.

universe u v

inductive Box : Sort (imax (u+1) v) where
  | mk : Sort (imax u v) → Box
