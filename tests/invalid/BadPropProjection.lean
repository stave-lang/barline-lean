-- Negative soundness test: data must not be projected out of a proof.

structure Hidden : Prop where
  val : Nat

def val (h : Hidden) : Nat := h.val

theorem same : Hidden.mk 0 = Hidden.mk 1 := rfl

theorem oops : 0 = 1 := congrArg val same
