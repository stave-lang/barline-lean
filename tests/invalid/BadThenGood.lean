-- The error in the first theorem must not hide behind the ones that follow.
theorem wrong : 1 = 2 := by decide

theorem right : 1 + 1 = 2 := rfl
