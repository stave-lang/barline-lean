-- `omega` on goals that need a case split, truncated subtraction or a divisibility argument.

theorem ne_of_pos (n : Nat) (hn : 0 < n) : n ≠ 0 := by omega
theorem not_eq_of_pos (n : Nat) (hn : 0 < n) : ¬ n = 0 := by omega
theorem pos_of_ne (n : Nat) (h : n ≠ 0) : 0 < n := by omega
theorem ne_or_eq (n : Nat) : n ≠ 0 ∨ n = 0 := by omega
theorem three_cases (n : Nat) (h : n < 3) : n = 0 ∨ n = 1 ∨ n = 2 := by omega
theorem above_three (n : Nat) (h : n ≠ 0) (h1 : n ≠ 1) (h2 : n ≠ 2) : 3 ≤ n := by omega
theorem lt_or_gt (a b : Int) (h : a ≠ b) : a < b ∨ a > b := by omega

theorem split_or' (a b : Nat) (h : a < b ∨ b < 5) : a < b ∨ b ≤ 4 := by omega
theorem eq_of_not_or (a b : Nat) (h : ¬ (a < b ∨ b < a)) : a = b := by omega
theorem ge_of_not_and (a b : Nat) (h : ¬ (a < 3 ∧ b < 3)) (h2 : a < 2) : 3 ≤ b := by omega
theorem from_iff (a b : Nat) (h : a < b ↔ b < 5) (h2 : b = 3) : a < 3 := by omega
theorem from_imp (a b : Nat) (h : a < 5 → b < 5) (h2 : a = 1) : b < 7 := by omega

theorem sub_le' (a b : Nat) : a - b ≤ a := by omega
theorem sub_eq_zero' (a b : Nat) (h : a ≤ b) : a - b = 0 := by omega
theorem add_of_sub (a b c : Nat) (h : a - b = c) (h2 : b ≤ a) : a = b + c := by omega
theorem sub_sub' (a b c : Nat) : a - b - c = a - (b + c) := by omega
theorem succ_le (a b : Nat) (h : ¬ (a = b)) (h2 : a ≤ b) : a + 1 ≤ b := by omega

theorem odd_ne_even (a b : Nat) (h : 2 * a + 1 = 2 * b) : False := by omega
theorem gcd_three (x y : Int) (h : 6 * x + 9 * y = 5) : False := by omega
theorem parity (n : Nat) (h : n % 2 = 1) (h2 : n % 4 = 2) : False := by omega
theorem odd_ne_zero (n : Nat) (h : n % 2 = 1) : n ≠ 0 := by omega
