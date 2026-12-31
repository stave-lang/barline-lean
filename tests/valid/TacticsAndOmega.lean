-- Cross-verification test: core tactics and omega over Nat, Int, UInt32, UInt64.

theorem prop_compose (p q r : Prop) (hpq : p → q) (hqr : q → r) : p → r := by
  intro hp
  apply hqr
  refine hpq ?_
  exact hp

theorem beta_dsimp_rw (a b : Nat) : (fun x => x + b) a = b + a := by
  dsimp only
  rw [Nat.add_comm]

def doubleVal (n : Nat) : Nat := n + n

theorem doubleVal_succ (n : Nat) : doubleVal (n + 1) = doubleVal n + 2 := by
  unfold doubleVal
  simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem bool_not_not (b : Bool) : (!(!b)) = b := by
  cases b <;> rfl

def clamp10 (n : Nat) : Nat :=
  if n ≤ 10 then n else 10

theorem clamp10_le (n : Nat) : clamp10 n ≤ 10 := by
  unfold clamp10
  split
  · assumption
  · exact Nat.le_refl 10

theorem excluded_middle_branch (p : Prop) : p ∨ ¬p := by
  by_cases h : p
  · exact Or.inl h
  · exact Or.inr h

theorem small_arith_decide : (17 * 19 = 323) ∧ (100 % 7 = 2) := by
  decide

theorem nat_omega_bound (a b : Nat) (h1 : a + b = 20) (h2 : a ≤ 7) : b ≥ 13 := by
  omega

theorem int_omega_linear (x y : Int) (h1 : 2 * x - y = 5) (h2 : x + y = 7) :
    x = 4 ∧ y = 3 := by
  omega

theorem uint32_omega_arith (a b : UInt32) (h : a.toNat + b.toNat = 100) (ha : a.toNat ≤ 40) :
    b.toNat ≥ 60 := by
  omega

theorem uint32_bound_omega (x : UInt32) : x.toNat ≤ 4294967295 := by
  have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  omega

theorem uint64_omega_arith (a b : UInt64) (h : a.toNat + b.toNat = 1000) (hb : b.toNat ≤ 250) :
    a.toNat ≥ 750 := by
  omega

theorem uint64_bound_omega (x : UInt64) : x.toNat ≤ 18446744073709551615 := by
  have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  omega

#print axioms prop_compose
#print axioms beta_dsimp_rw
#print axioms doubleVal_succ
#print axioms bool_not_not
#print axioms clamp10_le
#print axioms excluded_middle_branch
#print axioms small_arith_decide
#print axioms nat_omega_bound
#print axioms int_omega_linear
#print axioms uint32_omega_arith
#print axioms uint32_bound_omega
#print axioms uint64_omega_arith
#print axioms uint64_bound_omega
