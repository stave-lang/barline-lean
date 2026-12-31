-- Cross-verification test: universe polymorphism, imax/max equivalences,
-- parameterized structures, projections, anonymous constructors, and struct literals.

universe u v w

theorem sort_imax_zero_eq_prop : (Sort (imax u 0) : Type 0) = Prop := rfl

theorem imax_zero_fn_eq_prop (α : Sort u) :
    ((α → True) : Sort (imax u 0)) = ((α → True) : Prop) := rfl

theorem imax_succ_eq_max (α : Sort u) (β : Type v) :
    ((α → β) : Sort (imax u (v + 1))) = ((α → β) : Sort (max u (v + 1))) := rfl

set_option linter.checkUnivs false in
theorem sort_max_comm :
    (Sort (max u v) : Type (max u v)) = (Sort (max v u) : Type (max v u)) := rfl

def piSort (α : Sort u) (β : α → Sort v) : Sort (imax u v + 1) :=
  Sort (imax u v)

def piType (α : Sort u) (β : α → Sort v) : Sort (imax u v) :=
  (a : α) → β a

structure Box (α : Type u) : Type u where
  val : α

structure Pair (α : Type u) (β : Type v) : Type (max u v) where
  fst : α
  snd : β

def boxMap {α : Type u} {β : Type v} (f : α → β) (b : Box α) : Box β :=
  { val := f b.val }

def pairMkLit {α : Type u} {β : Type v} (a : α) (b : β) : Pair α β :=
  { fst := a, snd := b }

def pairMkAnon {α : Type u} {β : Type v} (a : α) (b : β) : Pair α β :=
  ⟨a, b⟩

def pairSwap {α : Type u} {β : Type v} (p : Pair α β) : Pair β α :=
  ⟨p.snd, p.fst⟩

def sampleBox : Box Nat := { val := 41 }
def samplePair : Pair Nat Bool := ⟨7, true⟩

theorem pair_lit_eq_anon {α : Type u} {β : Type v} (a : α) (b : β) :
    pairMkLit a b = pairMkAnon a b := rfl

theorem pair_eta {α : Type u} {β : Type v} (p : Pair α β) :
    ({ fst := p.fst, snd := p.snd } : Pair α β) = p := rfl

theorem pair_swap_swap {α : Type u} {β : Type v} (p : Pair α β) :
    pairSwap (pairSwap p) = p := by
  cases p
  rfl

theorem box_map_id {α : Type u} (b : Box α) :
    boxMap (fun x => x) b = b := by
  cases b
  rfl

theorem box_map_comp {α : Type u} {β : Type v} {γ : Type w}
    (f : α → β) (g : β → γ) (b : Box α) :
    boxMap g (boxMap f b) = boxMap (fun x => g (f x)) b := rfl

theorem sample_proj_fst : samplePair.fst = 7 := rfl
theorem sample_proj_snd : samplePair.snd = true := rfl
theorem sample_box_val : (boxMap (fun n => n + 1) sampleBox).val = 42 := rfl

theorem pair_max_univ_comm (α : Type u) (β : Type v) :
    (Pair α β : Type (max u v)) = (Pair α β : Type (max v u)) := rfl

#print axioms sort_imax_zero_eq_prop
#print axioms imax_succ_eq_max
#print axioms pair_swap_swap
#print axioms box_map_comp
#print axioms pair_max_univ_comm
