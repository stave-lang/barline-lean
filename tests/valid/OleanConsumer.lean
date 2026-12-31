-- Cross-verification consumer module importing OleanProducer.

import OleanProducer

open OleanProducer

universe u v

namespace OleanConsumer

def liftDouble (t : Tagged Nat) : Tagged Nat :=
  mapTagged (fun n => n + n) t

def wrapBoth {α : Type u} {β : Type v} (a : α) (b : β) : MaybePair α β :=
  MaybePair.both a b

theorem liftDouble_tag (t : Tagged Nat) : (liftDouble t).tag = t.tag :=
  mapTagged_tag (fun n => n + n) t

theorem liftDouble_value (t : Tagged Nat) : (liftDouble t).value = t.value + t.value := rfl

theorem consumer_swap_roundtrip {α : Type u} {β : Type v} (a : α) (b : β) :
    swapMaybePair (swapMaybePair (wrapBoth a b)) = wrapBoth a b :=
  swapMaybePair_involution (MaybePair.both a b)

theorem consumer_taggedSum_symm (x y : Nat) :
    taggedSum { tag := 1, value := x } { tag := 2, value := y } =
    taggedSum { tag := 2, value := y } { tag := 1, value := x } :=
  taggedSum_comm { tag := 1, value := x } { tag := 2, value := y }

theorem consumer_mapTagged_id {α : Type u} (t : Tagged α) :
    mapTagged (fun x => x) t = t :=
  mapTagged_id t

end OleanConsumer

#print axioms OleanConsumer.liftDouble_tag
#print axioms OleanConsumer.liftDouble_value
#print axioms OleanConsumer.consumer_swap_roundtrip
#print axioms OleanConsumer.consumer_taggedSum_symm
#print axioms OleanConsumer.consumer_mapTagged_id
