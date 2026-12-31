namespace A
namespace B
def y : Nat := 5
theorem ty : y = 5 := rfl
def C.d : Nat := 6
end B
open B
example : y = 5 := ty
#check ty
end A
section
open A B
#check ty
open C
example : d = 6 := rfl
end
section
open A.B hiding y
#check ty
example : A.B.y = 5 := ty
def y : Nat := 7
example : y = 7 := rfl
end
section
open A.B renaming y → w, ty → tw
example : w = 5 := tw
#check tw
end
section
open A.B in
#check ty
open A.B (ty) in
example : A.B.y = 5 := ty
open A.B (y ty)
example : A.B.y = 5 := ty
end
section
open A
  B
example : A.B.y = 5 := ty
end
namespace E
export A.B (ty)
end E
example : A.B.y = 5 := E.ty
#check E.ty
#check A.B.ty
namespace E
#check A.B.ty
end E
open E
example : A.B.y = 5 := ty
example : A.B.y = 5 := by open A.B in exact ty
example : A.B.y = 5 := open A.B in ty
