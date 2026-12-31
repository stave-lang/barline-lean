-- Which section variables a declaration takes, and how far `in`, `open` and `namespace` reach.

universe u

section
variable {α : Type u} (x y : α) (h : x = y)

-- Takes `y` only: `x` and `h` are not in the statement
theorem self_eq : y = y := rfl
theorem use_self_eq : (3 : Nat) = 3 := self_eq 3

-- A definition takes what its body mentions
def pick : α := x
theorem use_pick : pick 5 = 5 := rfl
end

section
variable (n : Nat) (hn : 0 < n)

include hn in
theorem pos_ne : n ≠ 0 := by omega

-- `include .. in` ended with the theorem before
theorem plain : n = n := rfl
end

theorem use_pos_ne : (3 : Nat) ≠ 0 := pos_ne 3 (by decide)
theorem use_plain : (3 : Nat) = 3 := plain 3

namespace A
theorem _root_.at_root : True := trivial
theorem inside : True := at_root
end A

theorem use_at_root : True := at_root
theorem use_inside : True := A.inside

namespace N
def k : Nat := 3
end N

open N in
theorem k_is_three : k = 3 := rfl

theorem hex_bin_oct : 0x1F + 0b101 + 0o17 = 51 := rfl
theorem with_underscore : 1_000 = 1000 := rfl

#guard 1 + 1 == 2
#guard 2 < 3
