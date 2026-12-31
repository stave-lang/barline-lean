import Proofs.IrWp

set_option autoImplicit false

/-
  `Spec` says that a function returns. Where the arguments make it trap, this file says that instead:
  whatever the machine chooses, the run goes to the trap `k`, and nothing is returned.
-/
namespace BarlineLeanProofs

open Ir Ir.Code

inductive Traps (W : World) (k : TrapKind) : State → Prop
  | here {s : State} : (∃ site, ∀ c, step W.toFixed wcheck c s = .fin (.trap k site s.mem)) → Traps W k s
  | more {s s' : State} : (∀ c, step W.toFixed wcheck c s = .next s') → Traps W k s' → Traps W k s

section
variable {W : World} {k : TrapKind} {f : FnId} {b : Bid} {d : Dest} {p : Nat} {e : Names}
variable {fr : Frame} {rest : List Frame} {m : Mem} {x : Block}

theorem Traps.ends {s : State} (h : Traps W k s) : ∃ site n, Ends W wcheck s [] (.trap k site n) := by
  induction h with
  | @here s h => obtain ⟨site, h⟩ := h; exact ⟨site, s.mem, s, ⟨false, [], fun _ => 0⟩, .here s, h _⟩
  | more h _ ih =>
    obtain ⟨site, n, u, c, run, fin⟩ := ih
    exact ⟨site, n, u, c, .more (.silent (h ⟨false, [], fun _ => 0⟩)) run, fin⟩

theorem traps_start {bs : Array Block} {as : List Val} (hf : wcheck.body? f = some bs) (hx : bs[0]? = some x)
    (hs : slotLays wcheck.tab.types x = []) (hl : x.params.length ≤ as.length)
    (h : ∀ fr n, At f 0 .none 0 (Names.bind x.params as []) fr → Traps W k ⟨[fr], n⟩)
    (c : Choice) (s : State) (ht : start wcheck c f as m = some s) : Traps W k s := by
  have block : wcheck.block? f 0 = some x := by unfold Module.block?; rw [hf]; exact hx
  unfold start enter at ht
  rw [block] at ht
  dsimp only at ht
  rw [ite_eq_right (Nat.not_lt.mpr hl), hs] at ht
  cases hc : c.slots with
  | cons => rw [hc] at ht; cases ht
  | nil =>
    rw [hc] at ht
    cases ht
    exact h _ _ ⟨rfl, rfl, rfl, rfl, rfl, Agree.bind fun v => by simp [Env.val, Names.val]⟩

theorem step_inst {i : Inst} (ha : At f b d p e fr) (hb : wcheck.block? f b = some x) (hi : x.insts[p]? = some i)
    (hs : i.op ≠ .slot) (c : Choice) : step W.toFixed wcheck c ⟨fr :: rest, m⟩ = stepAct wcheck c fr rest m i
      (act W.toFixed wcheck.tables m c.fill i.op i.ty i.tys (i.args.map (e.opnd W.toFixed wcheck.tables))) := by
  unfold step
  dsimp only
  rw [ha.fn, ha.blk, hb]
  dsimp only
  rw [ha.pos, hi]
  dsimp only
  unfold stepInst
  rw [ite_eq_right hs, ha.env.opnds]
  rfl

theorem traps_here {i : Inst} (ha : At f b d p e fr) (hb : wcheck.block? f b = some x) (hi : x.insts[p]? = some i)
    (hs : i.op ≠ .slot)
    (h : ∀ fill, act W.toFixed wcheck.tables m fill i.op i.ty i.tys (i.args.map (e.opnd W.toFixed wcheck.tables)) = .trap k) :
    Traps W k ⟨fr :: rest, m⟩ :=
  .here ⟨i.site, fun c => by rw [step_inst ha hb hi hs, h]; rfl⟩

theorem traps_inst {i : Inst} {v : Val} (ha : At f b d p e fr) (hb : wcheck.block? f b = some x) (hi : x.insts[p]? = some i)
    (hs : i.op ≠ .slot)
    (hv : ∀ fill, act W.toFixed wcheck.tables m fill i.op i.ty i.tys (i.args.map (e.opnd W.toFixed wcheck.tables)) = .val (some v) m)
    (h : ∀ fr, At f b d (p + 1) (e.set i.res (some v)) fr → Traps W k ⟨fr :: rest, m⟩) :
    Traps W k ⟨fr :: rest, m⟩ :=
  .more (fun c => by rw [step_inst ha hb hi hs, hv]; rfl)
    (h (fr.after i.res (some v)) ⟨ha.fn, ha.blk, by simp only [Frame.after, ha.pos], ha.dest, ha.slots, ha.env.set _ _⟩)

theorem traps_cbr {c : Opnd} {t u : Target} {v : Bool} {y : Block} (ha : At f b d p e fr) (hb : wcheck.block? f b = some x)
    (hi : x.insts[p]? = none) (ht : x.term = .cbr c t u) (hv : e.opnd W.toFixed wcheck.tables c = .bool v)
    (hy : wcheck.block? f (if v then t else u).blk = some y)
    (h : ∀ fr, At f (if v then t else u).blk d 0
      (Names.bind y.params ((if v then t else u).args.map (e.opnd W.toFixed wcheck.tables)) e) fr → Traps W k ⟨fr :: rest, m⟩) :
    Traps W k ⟨fr :: rest, m⟩ := by
  obtain ⟨s', hj, hs⟩ : ∃ s', jump W.toFixed wcheck fr rest m (if v then t else u) = .next s' ∧ Traps W k s' := by
    unfold jump
    rw [ha.fn, hy]
    refine ⟨_, rfl, h _ ⟨rfl, rfl, rfl, ha.dest, ha.slots, ?_⟩⟩
    rw [ha.env.opnds]
    exact ha.env.bind
  refine .more (fun c' => ?_) hs
  rw [← hj]
  unfold step
  dsimp only
  rw [ha.fn, ha.blk, hb]
  dsimp only
  rw [ha.pos, hi]
  dsimp only
  rw [ht]
  show jump W.toFixed wcheck fr rest m (if (opnd W.toFixed wcheck.tab fr.env c).isTrue then t else u) = _
  rw [ha.env.opnd]
  show jump W.toFixed wcheck fr rest m (if (e.opnd W.toFixed wcheck.tables c).isTrue then t else u) = _
  rw [hv]; rfl

end

end BarlineLeanProofs
