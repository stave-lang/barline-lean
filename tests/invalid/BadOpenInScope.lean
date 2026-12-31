-- `open N in` reaches one declaration only.
namespace N
def k : Nat := 3
end N

open N in
theorem k_is_three : k = 3 := rfl

theorem k_is_unknown : k = 3 := rfl
