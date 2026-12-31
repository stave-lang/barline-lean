set_option autoImplicit false

namespace ByteClassSpec

/-- The ASCII code of a hexadecimal digit: `0` is 48, and 87 + 10 is `a`. See `hexLower_digit`. -/
def hexLower (n : UInt8) : UInt8 :=
  if n < 10 then 48 + n else 87 + n

/-- `A` to `Z`, `a` to `z`, `0` to `9`, `_`, `'` and `.` -/
def isIdentByte (b : UInt8) : Bool :=
  (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || (48 ≤ b && b ≤ 57) || b == 95 || b == 39 || b == 46

/-- A space, a tab or a carriage return. A line feed is none: it ends the line. -/
def isSpaceByte (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 13

end ByteClassSpec
