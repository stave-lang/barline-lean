-- `3` and `1` are the same element of `Fin 2`, so this is false. It holds only if the numerals are read as `Nat`.
theorem bad : (3 : Fin 2) ≠ 1 := by decide
