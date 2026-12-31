-- `False` is imported. A second one with a constructor would make every imported theorem about it useless.
inductive False : Prop where
  | intro : False
