-- Negative soundness test: function application argument type mismatch.

def takesNat (n : Nat) : Nat := n + 1

def bad : Nat := takesNat true
