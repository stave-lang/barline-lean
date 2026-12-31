/-! Regressions for well-founded mutual/`where` recursion, on-demand overlapping match equations,
scoped bare pattern names, leading-dot constructor functions, `bif`, `0#w.bits`, `congr n`,
`norm_cast` / `exact_mod_cast`, `obtain` / `rcases`, `simpa`, and `Id.run do` ranges. -/

namespace WellFoundedAndMatchEqs

/-! 1. Mutual and `where` well-founded recursion with GuessLex measures -/

inductive Tm | nm (n : Nat) | ap (l : List Tm)

mutual
def go (S T : List Nat) : Nat → Nat → List (Nat × Nat) → Nat × List Nat
  | n, m, l =>
    if m == 0 then (m, []) else
    match S.find? (· == m) with
    | some p => (p, [])
    | none => match n with
      | 0 => (m, [])
      | n + 1 => match T, l with
        | x :: _, y :: _ => if x = y.1 then let r := gos S T n m l; (r.1, r.2) else (m, [])
        | _, _ => (m, [])
def gos (S T : List Nat) : Nat → Nat → List (Nat × Nat) → Nat × List Nat
  | _, m, [] => (m, [])
  | n, m, (a, b) :: l => let r := go S T n (m + a + b) l; let q := gos S T n r.1 l; (q.1, r.1 :: q.2)
end

def walk (G : List Nat) (goal : Nat) : Nat → List Nat → Option (List Nat)
  | 0, _ => none
  | n + 1, D =>
    match D[goal]? with
    | some d => if d ≤ 3 then some D else goW n D
    | none => goW n D
where
  goW (n : Nat) (D : List Nat) : Option (List Nat) :=
    if G.isEmpty then none else walk G goal n (D ++ G)

inductive Ty | int | arr (u : Ty) (k : Nat) | ref (u : Nat) | adt (as : List Nat)

mutual
def face (key : Nat → Ty) : Nat → Nat → String
  | 0, _ => ".."
  | n + 1, t =>
    let f := face key n
    match key t with
    | .int => "i"
    | .arr _ k => s!"[{f k};{k}]"
    | .ref u => "&" ++ f u
    | .adt as => toString as ++ args key n as
def args (key : Nat → Ty) : Nat → List Nat → String
  | _, [] => ""
  | n, a :: as => face key n a ++ args key n as
end

def wf (n : Nat) : Nat := if h : n = 0 then 0 else 1 + wf (n / 2)
termination_by n
#guard wf 100 == 7

/-! 2. Equation unfolding for recursive functions with `simp` and `rw` -/

def bindAll : List Nat → List Nat → (Nat → Option Nat) → Nat → Option Nat
  | p :: ps, x :: xs, σ => bindAll ps xs (fun v => if v = p then some x else σ v)
  | _, _, σ => σ

theorem bindAll_notin {ps : List Nat} {xs : List Nat} {σ : Nat → Option Nat} {v : Nat} (h : v ∉ ps) :
    bindAll ps xs σ v = σ v := by
  induction ps generalizing xs σ with
  | nil => cases xs <;> rfl
  | cons p ps ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [bindAll]
      simp at h
      rw [ih h.2, if_neg h.1]

def bindOpt : List Nat → Option Nat → Option Nat
  | [], x => x
  | a :: l, x => bindOpt l (x.bind fun y => if y = a then none else some (y + a))

theorem s1 (x : Option Nat) (h : x.isSome = true) : (bindOpt [] x).isSome = true := by
  simp only [bindOpt]
  exact h

theorem s2 (x : Option Nat) (l : List Nat) (a : Nat)
    (h : (bindOpt l (x.bind fun y => if y = a then none else some (y + a))).isSome = true) :
    (bindOpt (a :: l) x).isSome = true := by
  simp only [bindOpt]
  exact h

/-! 3. Overlapping patterns, literal patterns, `@`-patterns, and on-demand match equations -/

inductive K | a (n : Nat) | b | c (x y : Bool) | d
def f1 : K → Nat → Nat | .a 0, 0 => 1 | .a (n + 1), m => n + m | _, _ => 7
def f2 (x : Char) : Nat := match x with | 'a' => 1 | 'b' => 2 | _ => 3
def f3 {α : Type} (l : List α) (h : l ≠ []) : α := match l with | x :: _ => x
def f4 (x : Nat × Nat) : Nat := let ⟨a, b⟩ := x; a + b
def f5 (x : Nat) : Nat := match x with | y@(n + 1) => y + n | 0 => 0
def f6 (n : Nat) (i : Fin n) (v : UInt8) : Nat := match v, i with | 3, ⟨0, _⟩ => 1 | 20, _ => 2 | _, i => i
def f8 (x : Array Nat) : Nat := match x with | #[a, b] => a + b | _ => 0
def key (k : K) : Option Nat := match k with | .a n => some n | _ => none
example : f1 (.a 0) 0 = 1 := rfl
example : f2 'b' = 2 := rfl
example : f8 #[4, 5] = 9 := by decide
#guard f6 3 1 20 == 2
theorem t1 (x : K) (h : key x = some 3) : x = .a 3 := by
  unfold key at h
  split at h
  · cases h; rfl
  · cases h

def calls (nr : Nat) (a : Nat → Nat) (b : Bool) : Bool :=
  match nr with
  | 0 | 17 | 217 => b && a 2 == 3
  | 318 => b
  | 59 => a 3 == 1
  | _ => false
example (a b) (h : calls 231 a b = true) : False := by simp [calls] at h
example (a b) : calls 318 a b = b := by simp [calls]
example (a b) : calls 17 a b = (b && a 2 == 3) := by simp only [calls]
example (n a b) (hn : n = 60) (h : calls n a b = true) : False := by rw [hn] at h; simp [calls] at h
example (c : Char) (h : c = 'b') : (match c with | 'a' => 1 | 'b' => 2 | _ => 3) = 2 := by subst h; simp
example (s : String) (h : s = "x") : (match s with | "y" => 1 | _ => 3) = 3 := by subst h; simp
example (s : UInt8) (h : s = 7) : (match s with | 4 => 1 | 7 => 2 | _ => 3) = 2 := by subst h; simp
example (s : Int) (h : s = -7) : (match s with | 4 => 1 | -7 => 2 | _ => 3) = 2 := by subst h; simp
example (b : Bool) : (match 200 + 31 with | 17 => b | _ => false) = false := by simp

/-! 4. Bare pattern variables vs dotted constructors, leading-dot functions, `<|`, `bif`, `0#w.bits` -/

inductive Width | w | x
def bareVar (v : Nat) : Nat := match v with | w => w + 1
def dotCtor : Width → Nat | .w => 0 | .x => 1
#guard bareVar 5 == 6 && dotCtor .w == 0

inductive F | given | place | glance (n : Nat)
def mapLead (as : List Nat) (l : List F) : List F := l ++ as.map .glance

inductive Sc | top (s : Sc) | out (s : Sc) | cut (n : Nat) | ret
def arm : Sc := .top <| .top <| .out <| .cut 1
def arm2 : List (Nat × Sc) := [(1, .top <| .out <| .cut 1)]

def pickBif (b : Bool) (x y : Nat) : Nat := bif b then x else y
#guard pickBif true 3 4 == 3 && pickBif false 3 4 == 4

structure WidthBox where
  bits : Nat
def zeroBits (wb : WidthBox) : BitVec wb.bits := 0#wb.bits
#guard (zeroBits ⟨8⟩).toNat == 0

/-! 5. `congr n`, `norm_cast`, `exact_mod_cast`, `obtain`/`rcases`, `simpa`, and `Id.run do` -/

example (f : Nat → Nat → Nat) (a b c d : Nat) (h1 : True → a = b) (h2 : True → c = d) :
    f a c = f b d := by
  congr 1
  · exact h1 trivial
  · exact h2 trivial

example (z : Int) (w : Nat) (h : ((2 ^ w : Nat) : Int) = z) : (2 : Int) ^ w = z := by
  norm_cast at h ⊢
example (w : Nat) : ((2 ^ w : Nat) : Int) = 2 ^ w := by norm_cast
example (a b : Nat) (h : (a : Int) < b) : a < b := by exact_mod_cast h
example (a b : Nat) (h : a < b) : (a : Int) < b := by exact_mod_cast h
example (a b c : Nat) (h : a + b < c) : (a : Int) + b < c := by exact_mod_cast h
example (a b c : Nat) (h : (a : Int) * b ≤ c) : a * b ≤ c := by exact_mod_cast h

structure Frame where
  fn : Nat
  blk : Nat
  pos : Nat
structure State where
  fs : List Frame
  m : Nat
structure Duo where
  A : Nat
  rel : List Frame → Frame → Nat → Nat → Prop
inductive Duo.On (K : Duo) (fs : List Frame) (g : Frame) (n m : Nat) : State → State → Prop
  | mk {ss ts : List Frame} : K.rel fs g n m → ss.length = K.A → ts.length = K.A →
      Duo.On K fs g n m ⟨fs ++ ss, n⟩ ⟨g :: ts, m⟩

theorem on1 {K : Duo} {fs : List Frame} {g g' : Frame} {n m : Nat} {s t : State}
    (h : K.On fs g n m s t) (q : ∀ n m, K.rel fs g n m → K.rel fs g' n m) :
    ∃ t', K.On fs g' n m s t' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨_, ⟨q _ _ h1, h2, h3⟩⟩

theorem on2 {K : Duo} {fs : List Frame} {g g' : Frame} {n m : Nat} {s t : State}
    (h : K.On fs g n m s t) (q : ∀ n m, K.rel fs g n m → K.rel fs g' n m) :
    ∃ t', t = t ∧ K.On fs g' n m s t' := by
  obtain ⟨h1, h2, h3⟩ := h
  rename_i ss _
  exact ⟨_, rfl, ⟨q _ _ h1, h2, h3⟩⟩

def walkOk (next : Nat → Nat → Nat) (test : Nat → Nat → Bool) : Nat → List Nat → Bool
  | _, [] => true
  | c, a :: l => test c a && walkOk next test (next c a) l

theorem walk_ok {next : Nat → Nat → Nat} {test : Nat → Nat → Bool} :
    ∀ {l : List Nat} {c : Nat}, walkOk next test c l = true →
    ∀ {k : Nat} {i : Nat}, l[k]? = some i → k = k
  | _, _, _, _, _, _ => rfl

theorem w1 {next test l c} (k2 : walkOk next test c l = true) (fr : Nat) (a : Nat) (hi : l[fr]? = some a) :
    fr = fr := by
  have k3 := walk_ok k2 (k := fr) (i := a) (by simpa using hi)
  exact k3

structure Mut where
  what : String
  at_ : String
  bs : Array Nat

def muts (bs : Array Nat) : List Mut := Id.run do
  let mut out : List Mut := []
  for (b, k) in bs.toList.zipIdx do
    let mut before : List (Nat × Nat) := if k = 0 then [] else [(b, k)]
    for (i, p) in [b, k].zipIdx do
      let at_ := s!"{k}.{p}"
      let add := fun (o : List Mut) kind g => ⟨kind, at_, bs.modify k g⟩ :: o
      if i != 3 then
        out := ⟨"drop " ++ (if p == 0 then "a" else "b"), at_, bs⟩ :: out
      if p + 1 < b then
        let j := (bs[p + 1]?).getD i
        let dep := match bs[j]? with | some r => r == 1 | none => false
        if !dep then out := add out "swap" (· + 1)
      before := before ++ [(i, p)]
  return out

#guard (muts #[2, 1]).length > 0

end WellFoundedAndMatchEqs
