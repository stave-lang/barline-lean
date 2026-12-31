/-! What `simp only`, `dsimp only`, `rw`, `unfold` and `split` leave behind has to be the same goal as in Lean. -/

opaque P {α : Type} : α → Prop
inductive V | bool (b : Bool) | int (z : Int)

/-! A rule that names a variable twice compares both places as they stand: `==` is not opened for `a = a`. -/

theorem not_eq (x y : Int) (h : x ≠ y) : V.bool (!(x == y)) = V.bool (decide (x ≠ y)) := by
  simp only [decide_not]
  simp [h]

/-! Structural recursion opens with arguments missing, if the ones that are there settle the patterns. -/

def walk (q : Nat → Nat → Prop) : List Nat → Nat → Nat → Prop
  | [], e, m => q e m
  | i :: is, _, _ => walk q is i i
def once (q : Nat → Nat → Prop) : List Nat → Nat → Nat → Prop
  | [], e, m => q e m
  | i :: _, _, m => q i m
theorem walk_nil (q : Nat → Nat → Prop) (h : P fun x y => q x y) : P (walk q []) := by
  dsimp only [walk]; exact h
theorem walk_one (q : Nat → Nat → Prop) (n : Nat) (h : P fun (_ _ : Nat) => q n n) : P (walk q [n]) := by
  dsimp only [walk]; exact h
theorem walk_stays (q : Nat → Nat → Prop) (l : List Nat) (h : P (walk q l)) : P (walk q l) := by
  fail_if_success dsimp only [walk]
  exact h
theorem once_stays (q : Nat → Nat → Prop) (h : P (once q [])) : P (once q []) := by
  fail_if_success dsimp only [once]
  exact h

/-! `unfold` keeps `have` and `match`; `rw [f]` takes the place where an equation of `f` fits. -/

def sel (n : Nat) (l : List Nat) : Bool :=
  let s := n + 1
  match l with
  | [] => decide (n ≤ s)
  | _ => decide (s ≤ n)
theorem sel_at (n : Nat) (l : List Nat) (h : sel n l = true) : sel n l = true := by
  unfold sel at h ⊢
  dsimp only at h
  cases l <;> exact h
def total : List Nat → Nat
  | [] => 0
  | t :: ts => t + total ts
theorem total_append : ∀ a b : List Nat, total (a ++ b) = total a + total b
  | [], b => by rw [List.nil_append, total, Nat.zero_add]
  | t :: a, b => by rw [List.cons_append, total, total, total_append a b, Nat.add_assoc]

/-! A variable below more than one binder. -/

def get (bs : List Nat) (s : Nat) : Option Nat := bs[s]?
theorem below (bs l : List Nat)
    (h : (l.all fun s => l.all fun t => get bs s == none || get bs t == get bs s) = true) :
    ∀ x ∈ l, ∀ y ∈ l, (get bs x == none || get bs y == get bs x) = true := by
  simp only [List.all_eq_true] at h
  exact h
theorem below_match (bs l : List Nat)
    (h : (l.all fun s => match bs[s]? with | some k => s == k | none => false) = true) :
    ∀ x ∈ l, (match bs[x]? with | some k => x == k | none => false) = true := by
  simp only [List.all_eq_true] at h
  exact h

/-! A variable of a structure fits the pattern of its constructor. -/

theorem open_pair (a : Nat × Bool)
    (h : (match (2, 5, true), (2, a) with
      | (2, s1, b1), (2, s2, b2) => decide (s1 = s2) && b1 && b2
      | _, _ => false) = true) : (decide (5 = a.1) && true && a.2) = true := by
  simp only at h
  exact h

/-! A block that learns from the goal what its hypothesis says, and a `match` on a constructor. -/

theorem late (p : Nat → Bool) (r v x y : Nat) (k : p r = false) (hv : p v = true) :
    (if r = v then x else y) = y := by
  rw [ite_eq_right fun c => by rw [c, hv] at k; cases k]
inductive End | trap (k : Nat) (s : Option Nat) (m : Nat) | ret
def tight : End → Prop
  | .trap 5 none _ => True
  | _ => False
theorem tight_any (k : Nat) (s : Option Nat) (m n : Nat) : tight (.trap k s m) → tight (.trap k s n) := by
  unfold tight
  split <;> simp_all
