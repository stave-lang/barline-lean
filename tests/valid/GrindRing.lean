abbrev Word := BitVec 64

theorem g_shift {a b c d p q r s : Word} (h : p + s = q + r) :
    a + c + p - (b + d + q) = a + c + r - (b + d + s) := by
  grind

theorem g_shift2 {a b c d p q r s : Word} (h : p + s = q + r) :
    a + c + p - (b + c + q) = a + d + r - (b + d + s) := by
  grind

theorem g_shift0 (a c p q : Word) : a + c + p - (a + c + q) = p - q := by
  grind

theorem g_moved {a b u v : Word} (h : a + (u + v) = b + v) : b - a = u := by
  grind

theorem g_int_ring (x y z : Int) (h : x + y = z) : z - x - y = 0 := by
  grind

theorem g_mul_lit (a : Word) : a + 0 + 2 * a = 3 * a := by
  grind

theorem g_omega (n m : Nat) (h1 : n < m) (h2 : m ≤ n + 1) : m = n + 1 := by
  grind

theorem g_chain {a b c d : Word} (h1 : a = b) (h2 : b = c) (h3 : c = d) : a - d = 0 := by
  grind

theorem g_and {a b c d : Word} (h : a = b ∧ c = d) : a + c = b + d := by
  grind
