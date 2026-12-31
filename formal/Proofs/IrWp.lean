import IrCode.Words
import Extracted.BarlineLeanIr

set_option autoImplicit false

namespace BarlineLeanProofs

open Ir Ir.Code

/-
  Type table in Extracted.BarlineLeanIr:
    0 = u64   (.int false .w64)
    1 = u32   (.int false .w32)
    2 = bool  (.bool)
    3 = usize (.int false .size), 64 bits on aarch64, so its values are written as `UInt64`
    4 = u8    (.int false .w8)
    5 = (u32, u32)
-/

theorem u32_fits (x : UInt32) : (IT.mk false 32).fits (x.toNat : Int) = true :=
  (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (Int.natCast_nonneg _),
    decide_eq_true (show (x.toNat : Int) ≤ (4294967295 : Int) by have := x.toNat_lt; omega)⟩

theorem u64_fits (x : UInt64) : (IT.mk false 64).fits (x.toNat : Int) = true :=
  (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (Int.natCast_nonneg _),
    decide_eq_true (show (x.toNat : Int) ≤ (18446744073709551615 : Int) by have := x.toNat_lt; omega)⟩

theorem wrap_u32_nat (z : Nat) : (IT.mk false 32).wrap (z : Int) = ((z % 2 ^ 32 : Nat) : Int) := by
  show (if false = true ∧ _ then _ else (((z : Int) % (2 ^ 32 : Nat)).toNat : Int)) = _
  rw [ite_eq_right (by simp)]; omega

theorem wrap_u64_nat (z : Nat) : (IT.mk false 64).wrap (z : Int) = ((z % 2 ^ 64 : Nat) : Int) := by
  show (if false = true ∧ _ then _ else (((z : Int) % (2 ^ 64 : Nat)).toNat : Int)) = _
  rw [ite_eq_right (by simp)]; omega

theorem rep_u32 (x : UInt32) : (IT.mk false 32).rep x.toNat = x.toNat := by
  have := x.toNat_lt; unfold IT.rep; simp only [Nat.reducePow]; omega

theorem rep_u64 (x : UInt64) : (IT.mk false 64).rep x.toNat = x.toNat := by
  have := x.toNat_lt; unfold IT.rep; simp only [Nat.reducePow]; omega

theorem u8_fits (x : UInt8) : (IT.mk false 8).fits (x.toNat : Int) = true :=
  (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (Int.natCast_nonneg _),
    decide_eq_true (show (x.toNat : Int) ≤ (255 : Int) by have := x.toNat_lt; omega)⟩

theorem u64_wrap_u64 (x : UInt64) : (IT.mk false 64).wrap (x.toNat : Int) = (x.toNat : Int) := by
  rw [wrap_u64_nat, Nat.mod_eq_of_lt x.toNat_lt]

theorem u64_wrap_u32 (x : UInt64) :
    (IT.mk false 32).wrap (x.toNat : Int) = (x.toUInt32.toNat : Int) := by
  show (if false = true ∧ _ then _ else (((x.toNat : Int) % (2 ^ 32 : Nat)).toNat : Int)) = _
  rw [ite_eq_right (by simp), UInt64.toNat_toUInt32]; omega

theorem u32_wrap_u64 (x : UInt32) :
    (IT.mk false 64).wrap (x.toNat : Int) = (x.toUInt64.toNat : Int) := by
  have hlt := x.toNat_lt
  show (if false = true ∧ _ then _ else (((x.toNat : Int) % (2 ^ 64 : Nat)).toNat : Int)) = _
  rw [ite_eq_right (by simp), UInt32.toNat_toUInt64]; omega

@[simp] theorem wcheck_bind_nil (e : Names) : Names.bind [] [] e = e := rfl
@[simp] theorem wcheck_bind_cons (p : Vid) (t : Ty) (ps : List (Vid × Ty)) (v : Val) (vs : List Val) (e : Names) :
    Names.bind ((p, t) :: ps) (v :: vs) e = Names.bind ps vs ((p, v) :: e) := rfl
@[simp] theorem wcheck_set_some (e : Names) (r : Vid) (v : Val) :
    e.set (some r) (some v) = (r, v) :: e := rfl
@[simp] theorem wcheck_val_cons_hit (r : Vid) (v : Val) (e : Names) :
    Names.val ((r, v) :: e) r = v := by simp [Names.val]
@[simp] theorem wcheck_val_cons_miss {r q : Vid} (h : q ≠ r) (v : Val) (e : Names) :
    Names.val ((r, v) :: e) q = Names.val e q := by simp [Names.val, h.symm]
@[simp] theorem wcheck_opnd_int_0 (F : Fixed) (e : Names) (z : Int) :
    e.opnd F wcheck.tables (.int z (some 0)) = .int z := rfl
@[simp] theorem wcheck_opnd_int_1 (F : Fixed) (e : Names) (z : Int) :
    e.opnd F wcheck.tables (.int z (some 1)) = .int z := rfl
@[simp] theorem wcheck_opnd_int_2 (F : Fixed) (e : Names) (z : Int) :
    e.opnd F wcheck.tables (.int z (some 2)) = .bool (z != 0) := rfl
@[simp] theorem wcheck_opnd_int_3 (F : Fixed) (e : Names) (z : Int) :
    e.opnd F wcheck.tables (.int z (some 3)) = .int z := rfl
@[simp] theorem wcheck_opnd_int_4 (F : Fixed) (e : Names) (z : Int) :
    e.opnd F wcheck.tables (.int z (some 4)) = .int z := rfl
@[simp] theorem wcheck_opnd_val (F : Fixed) {B : Tables} (e : Names) (r : Vid) :
    e.opnd F B (.val r) = e.val r := rfl

theorem of_wp_wcheck {W : World} {fid : FnId} {bs : Array Block} {x : Block} {args : List Val} {m : Mem} {Q : Post}
    (hf : wcheck.body? fid = some bs) (hx : bs[0]? = some x) (hs : slotLays wcheck.tables.types x = [])
    (k : Nat)
    (hwp : wpBlock W.toFixed wcheck.tables (Callee W wcheck) Q bs.toList k 0 args [] m)
    (hl : x.params.length ≤ args.length := by simp) :
    Spec W wcheck fid args m Q :=
  Spec.of_wp hf hx hs hl k hwp

theorem wpBlock_step_open {F : Fixed} {B : Tables} {call : Calls} {Q : Post} {bs : List Block}
    {k b : Nat} {e : Names} {m : Mem} {as : List Val} {x : Block}
    (hb : bs[b]? = some x)
    (h : wpInsts F B call (wpTerm F B (wpBlock F B call Q bs k) Q x.term) x.insts.toList (Names.bind x.params as e) m) :
    wpBlock F B call Q bs (k + 1) b as e m := by
  show wpOpen F B call (wpBlock F B call Q bs k) Q e m as (blockAt bs b)
  unfold blockAt; rw [hb]; exact h

theorem wpBlock_step_ret {F : Fixed} {B : Tables} {call : Calls} {Q : Post} {bs : List Block}
    {k b : Nat} {e : Names} {m : Mem} {as : List Val} {o : Option Opnd} {x : Block}
    (hb : bs[b]? = some x) (hp : x.params = []) (hi : x.insts = #[]) (ht : x.term = .ret o)
    (h : Q (o.map (e.opnd F B)) m) :
    wpBlock F B call Q bs (k + 1) b as e m := by
  show wpOpen F B call (wpBlock F B call Q bs k) Q e m as (blockAt bs b)
  unfold blockAt; rw [hb]
  simp only [wpOpen, hp, hi, Array.toList_empty, Names.bind, wpInsts, ht, wpTerm]
  exact h

theorem wp_cbr_bool {F : Fixed} {B : Tables} {go : Bid → List Val → Names → Mem → Prop} {Q : Post}
    {c : Opnd} {t f : Target} {e : Names} {m : Mem} (b : Bool)
    (hc : e.opnd F B c = .bool b)
    (ht : b = true → go t.blk (t.args.map (e.opnd F B)) e m)
    (hf : b = false → go f.blk (f.args.map (e.opnd F B)) e m) :
    wpTerm F B go Q (.cbr c t f) e m := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [hc] at h; exact ht h
  · rw [hc] at h; exact hf h

theorem wp_end_br1 {F : Fixed} {B : Tables} {call : Calls} {go : Bid → List Val → Names → Mem → Prop} {Q : Post}
    {dst : Bid} {a : Opnd} {v : Val} {e : Names} {m : Mem}
    (ha : e.opnd F B a = v)
    (h : go dst [v] e m) :
    wpInsts F B call (wpTerm F B go Q (.br ⟨dst, [a]⟩)) [] e m := by
  show go dst [e.opnd F B a] e m
  rw [ha]; exact h

@[simp] theorem wpInsts_nil {F : Fixed} {B : Tables} {call : Calls} {last : Names → Mem → Prop} {e : Names} {m : Mem} :
    wpInsts F B call last [] e m = last e m := rfl

@[simp] theorem wpTerm_ret {F : Fixed} {B : Tables} {go : Bid → List Val → Names → Mem → Prop} {Q : Post}
    {o : Option Opnd} {e : Names} {m : Mem} :
    wpTerm F B go Q (.ret o) e m = Q (o.map (e.opnd F B)) m := rfl

macro "ir_opnd" : tactic =>
  `(tactic| (simp only [List.map_nil, List.map_cons, wcheck_bind_cons, wcheck_bind_nil, wcheck_opnd_val,
    wcheck_opnd_int_0, wcheck_opnd_int_1, wcheck_opnd_int_2, wcheck_opnd_int_3, wcheck_opnd_int_4, wcheck_set_some,
    wcheck_val_cons_hit, wcheck_val_cons_miss, ne_eq, Nat.reduceEqDiff, not_false_eq_true]; try rfl))

-- The same behind a join of paths, where the names are only known by hypotheses
macro "ir_look" : tactic => `(tactic| (ir_opnd; try assumption))

section
variable {F : Fixed} {call : Calls} {last : Names → Mem → Prop} {is : List Inst} {e : Names} {m : Mem}
variable {r : Vid} {a b c : Opnd} {s : Option Nat}

-- Casts
theorem wp_cast_u64_to_u32 (x : UInt64)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.int (x.toUInt32.toNat : Int)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .cast .wrap, some 1, [a], [some 0], s⟩ :: is) e m := by
  refine ⟨show Op.cast .wrap ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.cast .wrap) (some 1) [some 0] [e.opnd F wcheck.tables a])
  rw [ha]
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((IT.mk false 32).wrap (x.toNat : Int))))) m
  rw [u64_wrap_u32]; exact h

theorem wp_cast_u32_to_u64 (x : UInt32)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.int (x.toUInt64.toNat : Int)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .cast .exact, some 0, [a], [some 1], s⟩ :: is) e m := by
  refine ⟨show Op.cast .exact ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.cast .exact) (some 0) [some 1] [e.opnd F wcheck.tables a])
  rw [ha]
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((IT.mk false 64).wrap (x.toNat : Int))))) m
  rw [u32_wrap_u64]; exact h

-- Selects
theorem wp_select_u32 (cond : Bool) (x y : UInt32)
    (hc : e.opnd F wcheck.tables c = .bool cond)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((if cond then x else y).toNat : Int)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .select, some 1, [c, a, b], [some 2, some 1, some 1], s⟩ :: is) e m := by
  refine ⟨show Op.select ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill .select (some 1) [some 2, some 1, some 1]
    [e.opnd F wcheck.tables c, e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [hc, ha, hb]
  cases cond <;> exact h

theorem wp_select_u64 (cond : Bool) (x y : UInt64)
    (hc : e.opnd F wcheck.tables c = .bool cond)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((if cond then x else y).toNat : Int)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .select, some 0, [c, a, b], [some 2, some 0, some 0], s⟩ :: is) e m := by
  refine ⟨show Op.select ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill .select (some 0) [some 2, some 0, some 0]
    [e.opnd F wcheck.tables c, e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [hc, ha, hb]
  cases cond <;> exact h

-- u32 comparisons
theorem wp_u32_eq (x y : UInt32)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.bool (x == y)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .total .eq, some 2, [a, b], [some 1, some 1], s⟩ :: is) e m := by
  refine ⟨show Op.total .eq ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.total .eq) (some 2) [some 1, some 1] [e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [ha, hb]
  have heq : ((x.toNat : Int) == (y.toNat : Int)) = (x == y) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt32.toNat_inj]; omega
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.bool ((x.toNat : Int) == (y.toNat : Int))))) m
  rw [heq]; exact h

theorem wp_u32_ne (x y : UInt32)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.bool (x != y)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .total .ne, some 2, [a, b], [some 1, some 1], s⟩ :: is) e m := by
  refine ⟨show Op.total .ne ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.total .ne) (some 2) [some 1, some 1] [e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [ha, hb]
  have hne : (!((x.toNat : Int) == (y.toNat : Int))) = (x != y) := by
    simp only [bne]
    rw [Bool.eq_iff_iff, Bool.not_eq_true', Bool.not_eq_true', beq_eq_false_iff_ne, beq_eq_false_iff_ne]
    constructor
    · intro hn heq; exact hn (by rw [heq])
    · intro hn heq; exact hn (UInt32.toNat_inj.mp (by omega))
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.bool (!((x.toNat : Int) == (y.toNat : Int)))))) m
  rw [hne]; exact h

theorem wp_u32_lt (x y : UInt32)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.bool (decide (x < y))))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .total .lt, some 2, [a, b], [some 1, some 1], s⟩ :: is) e m := by
  refine ⟨show Op.total .lt ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.total .lt) (some 2) [some 1, some 1] [e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [ha, hb]
  have hb' : ((if (x.toNat : Int) < (y.toNat : Int) then (1 : Int) else 0) != 0) = decide (x < y) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, UInt32.lt_iff_toNat_lt]; split <;> simp_all <;> omega
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.bool ((if (x.toNat : Int) < (y.toNat : Int) then (1 : Int) else 0) != 0)))) m
  rw [hb']; exact h

theorem wp_u32_gt (x y : UInt32)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.bool (decide (x > y))))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .total .gt, some 2, [a, b], [some 1, some 1], s⟩ :: is) e m := by
  refine ⟨show Op.total .gt ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.total .gt) (some 2) [some 1, some 1] [e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [ha, hb]
  have hb' : ((if (x.toNat : Int) > (y.toNat : Int) then (1 : Int) else 0) != 0) = decide (x > y) := by
    have hgt : x > y ↔ y.toNat < x.toNat := UInt32.lt_iff_toNat_lt
    rw [Bool.eq_iff_iff, decide_eq_true_eq, hgt]; split <;> simp_all <;> omega
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.bool ((if (x.toNat : Int) > (y.toNat : Int) then (1 : Int) else 0) != 0)))) m
  rw [hb']; exact h

-- u64 comparisons
theorem wp_u64_lt (x y : UInt64)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.bool (decide (x < y))))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .total .lt, some 2, [a, b], [some 0, some 0], s⟩ :: is) e m := by
  refine ⟨show Op.total .lt ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.total .lt) (some 2) [some 0, some 0] [e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [ha, hb]
  have hb' : ((if (x.toNat : Int) < (y.toNat : Int) then (1 : Int) else 0) != 0) = decide (x < y) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]; split <;> simp_all <;> omega
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.bool ((if (x.toNat : Int) < (y.toNat : Int) then (1 : Int) else 0) != 0)))) m
  rw [hb']; exact h

-- u32 arithmetic & bitwise
theorem wp_u32_addWrap (x y : UInt32)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((x + y).toNat : Int)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .total .addWrap, some 1, [a, b], [some 1, some 1], s⟩ :: is) e m := by
  refine ⟨show Op.total .addWrap ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.total .addWrap) (some 1) [some 1, some 1] [e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [ha, hb]
  have hv : (IT.mk false 32).wrap ((x.toNat : Int) + (y.toNat : Int)) = ((x + y).toNat : Int) := by
    rw [← Int.natCast_add, wrap_u32_nat, UInt32.toNat_add]
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((IT.mk false 32).wrap ((x.toNat : Int) + (y.toNat : Int)))))) m
  rw [hv]; exact h

theorem wp_u32_mulWrap (x y : UInt32)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((x * y).toNat : Int)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .total .mulWrap, some 1, [a, b], [some 1, some 1], s⟩ :: is) e m := by
  refine ⟨show Op.total .mulWrap ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.total .mulWrap) (some 1) [some 1, some 1] [e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [ha, hb]
  have hv : (IT.mk false 32).wrap ((x.toNat : Int) * (y.toNat : Int)) = ((x * y).toNat : Int) := by
    rw [← Int.natCast_mul, wrap_u32_nat, UInt32.toNat_mul]
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((IT.mk false 32).wrap ((x.toNat : Int) * (y.toNat : Int)))))) m
  rw [hv]; exact h

theorem wp_u32_and (x y : UInt32)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((x &&& y).toNat : Int)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .total .and, some 1, [a, b], [some 1, some 1], s⟩ :: is) e m := by
  refine ⟨show Op.total .and ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.total .and) (some 1) [some 1, some 1] [e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [ha, hb]
  have hv : (IT.mk false 32).wrap (((IT.mk false 32).rep x.toNat &&& (IT.mk false 32).rep y.toNat : Nat) : Int) = ((x &&& y).toNat : Int) := by
    rw [rep_u32, rep_u32, wrap_u32_nat, UInt32.toNat_and]
    exact congrArg Nat.cast (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left x.toNat_lt))
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((IT.mk false 32).wrap (((IT.mk false 32).rep x.toNat &&& (IT.mk false 32).rep y.toNat : Nat) : Int))))) m
  rw [hv]; exact h

theorem wp_u32_or (x y : UInt32)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((x ||| y).toNat : Int)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .total .or, some 1, [a, b], [some 1, some 1], s⟩ :: is) e m := by
  refine ⟨show Op.total .or ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.total .or) (some 1) [some 1, some 1] [e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [ha, hb]
  have hv : (IT.mk false 32).wrap (((IT.mk false 32).rep x.toNat ||| (IT.mk false 32).rep y.toNat : Nat) : Int) = ((x ||| y).toNat : Int) := by
    rw [rep_u32, rep_u32, wrap_u32_nat, UInt32.toNat_or]
    exact congrArg Nat.cast (Nat.mod_eq_of_lt (Nat.or_lt_two_pow x.toNat_lt y.toNat_lt))
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((IT.mk false 32).wrap (((IT.mk false 32).rep x.toNat ||| (IT.mk false 32).rep y.toNat : Nat) : Int))))) m
  rw [hv]; exact h

theorem wp_u32_xor (x y : UInt32)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((x ^^^ y).toNat : Int)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .total .xor, some 1, [a, b], [some 1, some 1], s⟩ :: is) e m := by
  refine ⟨show Op.total .xor ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.total .xor) (some 1) [some 1, some 1] [e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [ha, hb]
  have hv : (IT.mk false 32).wrap (((IT.mk false 32).rep x.toNat ^^^ (IT.mk false 32).rep y.toNat : Nat) : Int) = ((x ^^^ y).toNat : Int) := by
    rw [rep_u32, rep_u32, wrap_u32_nat, UInt32.toNat_xor]
    exact congrArg Nat.cast (Nat.mod_eq_of_lt (Nat.xor_lt_two_pow x.toNat_lt y.toNat_lt))
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((IT.mk false 32).wrap (((IT.mk false 32).rep x.toNat ^^^ (IT.mk false 32).rep y.toNat : Nat) : Int))))) m
  rw [hv]; exact h

theorem wp_u32_shlWrap (x y : UInt32)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((x <<< y).toNat : Int)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .total .shlWrap, some 1, [a, b], [some 1, some 1], s⟩ :: is) e m := by
  refine ⟨show Op.total .shlWrap ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.total .shlWrap) (some 1) [some 1, some 1] [e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [ha, hb]
  have hv : (IT.mk false 32).wrap ((x.toNat : Int) * (2 ^ (y.toNat % 32) : Nat)) = ((x <<< y).toNat : Int) := by
    rw [← Int.natCast_mul, wrap_u32_nat, UInt32.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hm : ((y.toNat : Int) % 32).toNat = y.toNat % 32 := by omega
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((IT.mk false 32).wrap ((x.toNat : Int) * (2 ^ ((y.toNat : Int) % 32).toNat : Nat)))))) m
  rw [hm, hv]; exact h

theorem wp_u32_shrWrap (x y : UInt32)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((x >>> y).toNat : Int)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .total .shrWrap, some 1, [a, b], [some 1, some 1], s⟩ :: is) e m := by
  refine ⟨show Op.total .shrWrap ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.total .shrWrap) (some 1) [some 1, some 1] [e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [ha, hb]
  have hm : ((y.toNat : Int) % 32).toNat = y.toNat % 32 := by omega
  have hv : (x.toNat : Int) / (2 ^ (y.toNat % 32) : Nat) = ((x >>> y).toNat : Int) := by
    rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; push_cast; rfl
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((x.toNat : Int) / (2 ^ ((y.toNat : Int) % 32).toNat : Nat))))) m
  rw [hm, hv]; exact h

-- u64 arithmetic & bitwise
theorem wp_u64_addWrap (x y : UInt64)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((x + y).toNat : Int)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .total .addWrap, some 0, [a, b], [some 0, some 0], s⟩ :: is) e m := by
  refine ⟨show Op.total .addWrap ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.total .addWrap) (some 0) [some 0, some 0] [e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [ha, hb]
  have hv : (IT.mk false 64).wrap ((x.toNat : Int) + (y.toNat : Int)) = ((x + y).toNat : Int) := by
    rw [← Int.natCast_add, wrap_u64_nat, UInt64.toNat_add]
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((IT.mk false 64).wrap ((x.toNat : Int) + (y.toNat : Int)))))) m
  rw [hv]; exact h

theorem wp_u64_and (x y : UInt64)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((x &&& y).toNat : Int)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .total .and, some 0, [a, b], [some 0, some 0], s⟩ :: is) e m := by
  refine ⟨show Op.total .and ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.total .and) (some 0) [some 0, some 0] [e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [ha, hb]
  have hv : (IT.mk false 64).wrap (((IT.mk false 64).rep x.toNat &&& (IT.mk false 64).rep y.toNat : Nat) : Int) = ((x &&& y).toNat : Int) := by
    rw [rep_u64, rep_u64, wrap_u64_nat, UInt64.toNat_and]
    exact congrArg Nat.cast (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left x.toNat_lt))
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((IT.mk false 64).wrap (((IT.mk false 64).rep x.toNat &&& (IT.mk false 64).rep y.toNat : Nat) : Int))))) m
  rw [hv]; exact h

theorem wp_u64_or (x y : UInt64)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((x ||| y).toNat : Int)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .total .or, some 0, [a, b], [some 0, some 0], s⟩ :: is) e m := by
  refine ⟨show Op.total .or ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.total .or) (some 0) [some 0, some 0] [e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [ha, hb]
  have hv : (IT.mk false 64).wrap (((IT.mk false 64).rep x.toNat ||| (IT.mk false 64).rep y.toNat : Nat) : Int) = ((x ||| y).toNat : Int) := by
    rw [rep_u64, rep_u64, wrap_u64_nat, UInt64.toNat_or]
    exact congrArg Nat.cast (Nat.mod_eq_of_lt (Nat.or_lt_two_pow x.toNat_lt y.toNat_lt))
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((IT.mk false 64).wrap (((IT.mk false 64).rep x.toNat ||| (IT.mk false 64).rep y.toNat : Nat) : Int))))) m
  rw [hv]; exact h

theorem wp_u64_shlWrap (x y : UInt64)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((x <<< y).toNat : Int)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .total .shlWrap, some 0, [a, b], [some 0, some 0], s⟩ :: is) e m := by
  refine ⟨show Op.total .shlWrap ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.total .shlWrap) (some 0) [some 0, some 0] [e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [ha, hb]
  have hv : (IT.mk false 64).wrap ((x.toNat : Int) * (2 ^ (y.toNat % 64) : Nat)) = ((x <<< y).toNat : Int) := by
    rw [← Int.natCast_mul, wrap_u64_nat, UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hm : ((y.toNat : Int) % 64).toNat = y.toNat % 64 := by omega
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((IT.mk false 64).wrap ((x.toNat : Int) * (2 ^ ((y.toNat : Int) % 64).toNat : Nat)))))) m
  rw [hm, hv]; exact h

theorem wp_u64_shrWrap (x y : UInt64)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((x >>> y).toNat : Int)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .total .shrWrap, some 0, [a, b], [some 0, some 0], s⟩ :: is) e m := by
  refine ⟨show Op.total .shrWrap ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.total .shrWrap) (some 0) [some 0, some 0] [e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [ha, hb]
  have hm : ((y.toNat : Int) % 64).toNat = y.toNat % 64 := by omega
  have hv : (x.toNat : Int) / (2 ^ (y.toNat % 64) : Nat) = ((x >>> y).toNat : Int) := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; push_cast; rfl
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((x.toNat : Int) / (2 ^ ((y.toNat : Int) % 64).toNat : Nat))))) m
  rw [hm, hv]; exact h

theorem wp_u64_xor (x y : UInt64)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((x ^^^ y).toNat : Int)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .total .xor, some 0, [a, b], [some 0, some 0], s⟩ :: is) e m := by
  refine ⟨show Op.total .xor ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.total .xor) (some 0) [some 0, some 0] [e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [ha, hb]
  have hv : (IT.mk false 64).wrap (((IT.mk false 64).rep x.toNat ^^^ (IT.mk false 64).rep y.toNat : Nat) : Int) = ((x ^^^ y).toNat : Int) := by
    rw [rep_u64, rep_u64, wrap_u64_nat, UInt64.toNat_xor]
    exact congrArg Nat.cast (Nat.mod_eq_of_lt (Nat.xor_lt_two_pow x.toNat_lt y.toNat_lt))
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((IT.mk false 64).wrap (((IT.mk false 64).rep x.toNat ^^^ (IT.mk false 64).rep y.toNat : Nat) : Int))))) m
  rw [hv]; exact h

theorem wp_u64_mulWrap (x y : UInt64)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((x * y).toNat : Int)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .total .mulWrap, some 0, [a, b], [some 0, some 0], s⟩ :: is) e m := by
  refine ⟨show Op.total .mulWrap ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.total .mulWrap) (some 0) [some 0, some 0] [e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [ha, hb]
  have hv : (IT.mk false 64).wrap ((x.toNat : Int) * (y.toNat : Int)) = ((x * y).toNat : Int) := by
    rw [← Int.natCast_mul, wrap_u64_nat, UInt64.toNat_mul]
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((IT.mk false 64).wrap ((x.toNat : Int) * (y.toNat : Int)))))) m
  rw [hv]; exact h

theorem wp_u64_eq (x y : UInt64)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.bool (x == y)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .total .eq, some 2, [a, b], [some 0, some 0], s⟩ :: is) e m := by
  refine ⟨show Op.total .eq ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.total .eq) (some 2) [some 0, some 0] [e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [ha, hb]
  have heq : ((x.toNat : Int) == (y.toNat : Int)) = (x == y) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj]; omega
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.bool ((x.toNat : Int) == (y.toNat : Int))))) m
  rw [heq]; exact h

-- u32, the rest
theorem wp_u32_subWrap (x y : UInt32)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((x - y).toNat : Int)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .total .subWrap, some 1, [a, b], [some 1, some 1], s⟩ :: is) e m := by
  refine ⟨show Op.total .subWrap ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.total .subWrap) (some 1) [some 1, some 1] [e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [ha, hb]
  have hv : (IT.mk false 32).wrap ((x.toNat : Int) - (y.toNat : Int)) = ((x - y).toNat : Int) := by
    have := x.toNat_lt
    have := y.toNat_lt
    show (if false = true ∧ _ then _ else ((((x.toNat : Int) - (y.toNat : Int)) % (2 ^ 32 : Nat)).toNat : Int)) = _
    rw [ite_eq_right (by simp), UInt32.toNat_sub]; omega
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((IT.mk false 32).wrap ((x.toNat : Int) - (y.toNat : Int)))))) m
  rw [hv]; exact h

theorem wp_u32_not (x : UInt32)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((~~~x).toNat : Int)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .total .not, some 1, [a], [some 1], s⟩ :: is) e m := by
  refine ⟨show Op.total .not ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.total .not) (some 1) [some 1] [e.opnd F wcheck.tables a])
  rw [ha]
  have hv : (IT.mk false 32).wrap ((2 ^ 32 : Int) - 1 - ((IT.mk false 32).rep x.toNat : Nat)) = ((~~~x).toNat : Int) := by
    have := x.toNat_lt
    have hz : (2 ^ 32 : Int) - 1 - (x.toNat : Nat) = ((2 ^ 32 - 1 - x.toNat : Nat) : Int) := by omega
    rw [rep_u32, hz, wrap_u32_nat, UInt32.toNat_not]; simp only [UInt32.size]; omega
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((IT.mk false 32).wrap ((2 ^ 32 : Int) - 1 - ((IT.mk false 32).rep x.toNat : Nat)))))) m
  rw [hv]; exact h

-- usize. A trap is `False` here, so the rule of `-` asks for the reason why it cannot overflow.
theorem wp_cast_u32_to_usize (x : UInt32)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.int (x.toUInt64.toNat : Int)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .cast .exact, some 3, [a], [some 1], s⟩ :: is) e m := by
  refine ⟨show Op.cast .exact ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.cast .exact) (some 3) [some 1] [e.opnd F wcheck.tables a])
  rw [ha]
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((IT.mk false 64).wrap (x.toNat : Int))))) m
  rw [u32_wrap_u64]; exact h

theorem wp_cast_u64_to_usize (x : UInt64)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.int (x.toNat : Int)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .cast .wrap, some 3, [a], [some 0], s⟩ :: is) e m := by
  refine ⟨show Op.cast .wrap ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.cast .wrap) (some 3) [some 0] [e.opnd F wcheck.tables a])
  rw [ha]
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((IT.mk false 64).wrap (x.toNat : Int))))) m
  rw [u64_wrap_u64]; exact h

theorem wp_cast_usize_to_u64 (x : UInt64)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.int (x.toNat : Int)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .cast .wrap, some 0, [a], [some 3], s⟩ :: is) e m := by
  refine ⟨show Op.cast .wrap ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.cast .wrap) (some 0) [some 3] [e.opnd F wcheck.tables a])
  rw [ha]
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((IT.mk false 64).wrap (x.toNat : Int))))) m
  rw [u64_wrap_u64]; exact h

theorem wp_usize_and (x y : UInt64)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((x &&& y).toNat : Int)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .total .and, some 3, [a, b], [some 3, some 3], s⟩ :: is) e m := by
  refine ⟨show Op.total .and ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.total .and) (some 3) [some 3, some 3] [e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [ha, hb]
  have hv : (IT.mk false 64).wrap (((IT.mk false 64).rep x.toNat &&& (IT.mk false 64).rep y.toNat : Nat) : Int) = ((x &&& y).toNat : Int) := by
    rw [rep_u64, rep_u64, wrap_u64_nat, UInt64.toNat_and]
    exact congrArg Nat.cast (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left x.toNat_lt))
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((IT.mk false 64).wrap (((IT.mk false 64).rep x.toNat &&& (IT.mk false 64).rep y.toNat : Nat) : Int))))) m
  rw [hv]; exact h

theorem wp_usize_sub (x y : UInt64) (hle : y ≤ x)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((x - y).toNat : Int)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .arith .sub, some 3, [a, b], [some 3, some 3], s⟩ :: is) e m := by
  refine ⟨show Op.arith .sub ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.arith .sub) (some 3) [some 3, some 3] [e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [ha, hb]
  have hn : y.toNat ≤ x.toNat := UInt64.le_iff_toNat_le.mp hle
  have hv : ((x.toNat : Int) - (y.toNat : Int)) = ((x - y).toNat : Int) := by
    rw [UInt64.toNat_sub_of_le x y hle]; omega
  rw [act_arith (by rfl : exactOp wcheck.tables (.arith .sub) (some 3) [some 3, some 3] = true)]
  show wpAct _ m _ e _ (Res.act (.int false .size) m ((IT.mk false 64).keep ((x.toNat : Int) - (y.toNat : Int))))
  rw [hv, IT.keep, ite_eq_left (u64_fits (x - y))]
  exact h

-- u8
theorem wp_u8_eq (x y : UInt8)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.bool (x == y)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .total .eq, some 2, [a, b], [some 4, some 4], s⟩ :: is) e m := by
  refine ⟨show Op.total .eq ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.total .eq) (some 2) [some 4, some 4] [e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [ha, hb]
  have heq : ((x.toNat : Int) == (y.toNat : Int)) = (x == y) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt8.toNat_inj]; omega
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.bool ((x.toNat : Int) == (y.toNat : Int))))) m
  rw [heq]; exact h

theorem wp_u8_lt (x y : UInt8)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.bool (decide (x < y))))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .total .lt, some 2, [a, b], [some 4, some 4], s⟩ :: is) e m := by
  refine ⟨show Op.total .lt ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.total .lt) (some 2) [some 4, some 4] [e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [ha, hb]
  have hb' : ((if (x.toNat : Int) < (y.toNat : Int) then (1 : Int) else 0) != 0) = decide (x < y) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, UInt8.lt_iff_toNat_lt]; split <;> simp_all <;> omega
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.bool ((if (x.toNat : Int) < (y.toNat : Int) then (1 : Int) else 0) != 0)))) m
  rw [hb']; exact h

theorem wp_u8_le (x y : UInt8)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.bool (decide (x ≤ y))))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .total .le, some 2, [a, b], [some 4, some 4], s⟩ :: is) e m := by
  refine ⟨show Op.total .le ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.total .le) (some 2) [some 4, some 4] [e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [ha, hb]
  have hb' : ((if (x.toNat : Int) ≤ (y.toNat : Int) then (1 : Int) else 0) != 0) = decide (x ≤ y) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, UInt8.le_iff_toNat_le]; split <;> simp_all <;> omega
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.bool ((if (x.toNat : Int) ≤ (y.toNat : Int) then (1 : Int) else 0) != 0)))) m
  rw [hb']; exact h

theorem wp_u8_ge (x y : UInt8)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.bool (decide (y ≤ x))))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .total .ge, some 2, [a, b], [some 4, some 4], s⟩ :: is) e m := by
  refine ⟨show Op.total .ge ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.total .ge) (some 2) [some 4, some 4] [e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [ha, hb]
  have hb' : ((if (y.toNat : Int) ≤ (x.toNat : Int) then (1 : Int) else 0) != 0) = decide (y ≤ x) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, UInt8.le_iff_toNat_le]; split <;> simp_all <;> omega
  show wpInsts F wcheck.tables call last is (e.set (some r) (some (.bool ((if (y.toNat : Int) ≤ (x.toNat : Int) then (1 : Int) else 0) != 0)))) m
  rw [hb']; exact h

theorem wp_u8_add (x y : UInt8) (hlt : x.toNat + y.toNat < 256)
    (ha : e.opnd F wcheck.tables a = .int (x.toNat : Int))
    (hb : e.opnd F wcheck.tables b = .int (y.toNat : Int))
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some (.int ((x + y).toNat : Int)))) m) :
    wpInsts F wcheck.tables call last (⟨some r, .arith .add, some 4, [a, b], [some 4, some 4], s⟩ :: is) e m := by
  refine ⟨show Op.arith .add ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill (.arith .add) (some 4) [some 4, some 4] [e.opnd F wcheck.tables a, e.opnd F wcheck.tables b])
  rw [ha, hb]
  have hv : ((x.toNat : Int) + (y.toNat : Int)) = ((x + y).toNat : Int) := by
    rw [UInt8.toNat_add]; omega
  rw [act_arith (by rfl : exactOp wcheck.tables (.arith .add) (some 4) [some 4, some 4] = true)]
  show wpAct _ m _ e _ (Res.act (.int false .w8) m ((IT.mk false 8).keep ((x.toNat : Int) + (y.toNat : Int))))
  rw [hv, IT.keep, ite_eq_left (u8_fits (x + y))]
  exact h

-- (u32, u32)
theorem wp_pair_fst (x y : Val)
    (ha : e.opnd F wcheck.tables a = .agg [x, y])
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some x)) m) :
    wpInsts F wcheck.tables call last (⟨some r, .get, some 1, [a, .int 0 (some 3)], [some 5, some 3], s⟩ :: is) e m := by
  refine ⟨show Op.get ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill .get (some 1) [some 5, some 3] [e.opnd F wcheck.tables a, .int 0])
  rw [ha]; exact h

theorem wp_pair_snd (x y : Val)
    (ha : e.opnd F wcheck.tables a = .agg [x, y])
    (h : wpInsts F wcheck.tables call last is (e.set (some r) (some y)) m) :
    wpInsts F wcheck.tables call last (⟨some r, .get, some 1, [a, .int 1 (some 3)], [some 5, some 3], s⟩ :: is) e m := by
  refine ⟨show Op.get ≠ Op.slot by decide, fun fill => ?_⟩
  show wpAct _ m _ e _ (act F wcheck.tables m fill .get (some 1) [some 5, some 3] [e.opnd F wcheck.tables a, .int 1])
  rw [ha]; exact h

end

/-- A direct call of a function whose theorem is known: it gives `v` and leaves the memory alone. -/
theorem wp_call {W : World} {last : Names → Mem → Prop} {is : List Inst} {e : Names} {m : Mem} {r : Vid}
    {f : FnId} {ty : Option Ty} {args : List Opnd} {tys : List (Option Ty)} {s : Option Nat}
    {as : List Val} {v : Val} {g : Fn} {bs : Array Block}
    (hs : Spec W wcheck f as m fun v' n => v' = some v ∧ n = m)
    (hg : wcheck.fn? f = some g) (hb : g.body = some bs)
    (ha : args.map (e.opnd W.toFixed wcheck.tables) = as)
    (ht : g.head.fits wcheck.tables.types as ty = true)
    (h : wpInsts W.toFixed wcheck.tables (Callee W wcheck) last is ((r, v) :: e) m) :
    wpInsts W.toFixed wcheck.tables (Callee W wcheck) last (⟨some r, .call f, ty, args, tys, s⟩ :: is) e m := by
  refine ⟨fun hc => (by cases hc), fun fill => ?_⟩
  show wpAct _ m _ e _ (act W.toFixed wcheck.tables m fill (.call f) ty tys (args.map (e.opnd W.toFixed wcheck.tables)))
  rw [ha]
  refine ⟨⟨g, bs, hg, hb, ht⟩, hs.mono fun v' n hv => ?_⟩
  rw [hv.1, hv.2]; exact h

end BarlineLeanProofs
