-- Cross-verification test: deterministic IO main checksum over core scalar
-- and container types for byte-for-byte --run parity.

def sumNat : Nat → Nat
  | 0 => 0
  | n + 1 => sumNat n + (n + 1)

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def optScore : Option Nat → Nat
  | some n => n + 7
  | none => 3

def main : IO Unit := do
  let u8a : UInt8 := (13 : UInt8) * (17 : UInt8) + (5 : UInt8)
  let u8b : UInt8 := (250 : UInt8) + (10 : UInt8)
  let u8Part : Nat := u8a.toNat + u8b.toNat

  let u32Val : UInt32 := (12345 : UInt32) * (678 : UInt32) + (91 : UInt32)
  let u32Part : Nat := u32Val.toNat

  let u64Val : UInt64 := (1000003 : UInt64) * (999983 : UInt64) + (42 : UInt64)
  let u64Part : Nat := u64Val.toNat % 1000000007

  let intPos : Int := (42 : Int) * 3 - 15 - 7
  let intNeg : Int := -29
  let intPart : Nat := intPos.toNat + intNeg.natAbs

  let natPart : Nat := sumNat 10 + fact 6

  let b1 : Bool := (true && !false) || false
  let b2 : Bool := true && false
  let boolPart : Nat := (if b1 then 11 else 0) + (if b2 then 1 else 2)

  let label : String := "barline-lean"
  let strPart : Nat := label.length * 31 + label.utf8ByteSize

  let nums : List Nat := [3, 1, 4, 1, 5, 9]
  let listPart : Nat := nums.foldl (fun acc x => acc * 10 + x) 0

  let optPart : Nat := optScore (some 19) + optScore none

  let checksum : Nat :=
    u8Part + u32Part + u64Part + intPart + natPart + boolPart + strPart + listPart + optPart
  IO.println s!"EVAL_OK {checksum}"
