-- Negative soundness test: a safe theorem must not use an unsafe declaration.

unsafe axiom bad : False

theorem oops : False := bad
