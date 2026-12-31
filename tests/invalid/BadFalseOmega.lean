-- Negative soundness test: false UInt32 bound claimed via omega.

theorem bad : ∀ x : UInt32, x.toNat < 100 := by
  intro x
  omega
