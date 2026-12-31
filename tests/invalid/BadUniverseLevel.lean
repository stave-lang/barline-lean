-- Negative soundness test: Type u : Type u universe inconsistency.

universe u

def selfType : Type u := Type u
