namespace A
def x := 1
def y := 2
end A
open A hiding x
example : y = 2 := rfl
example : x = 1 := rfl
