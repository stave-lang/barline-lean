-- Cross-verification library module for bidirectional .olean interop tests.

universe u v

namespace OleanProducer

structure Tagged (α : Type u) : Type u where
  tag : Nat
  value : α

inductive MaybePair (α : Type u) (β : Type v) : Type (max u v) where
  | empty : MaybePair α β
  | both : α → β → MaybePair α β

def mapTagged {α : Type u} {β : Type v} (f : α → β) (t : Tagged α) : Tagged β :=
  { tag := t.tag, value := f t.value }

def swapMaybePair {α : Type u} {β : Type v} : MaybePair α β → MaybePair β α
  | .empty => .empty
  | .both a b => .both b a

def taggedSum (a b : Tagged Nat) : Nat :=
  a.value + b.value

theorem mapTagged_tag {α : Type u} {β : Type v} (f : α → β) (t : Tagged α) :
    (mapTagged f t).tag = t.tag := rfl

theorem mapTagged_id {α : Type u} (t : Tagged α) :
    mapTagged (fun x => x) t = t := by
  cases t
  rfl

theorem swapMaybePair_involution {α : Type u} {β : Type v} (m : MaybePair α β) :
    swapMaybePair (swapMaybePair m) = m := by
  cases m <;> rfl

theorem taggedSum_comm (a b : Tagged Nat) :
    taggedSum a b = taggedSum b a := by
  unfold taggedSum
  exact Nat.add_comm a.value b.value

end OleanProducer
