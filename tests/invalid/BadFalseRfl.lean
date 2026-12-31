-- Negative soundness test: false definitional equality proof via rfl.

theorem bad : (0 : Nat) = 1 := rfl
