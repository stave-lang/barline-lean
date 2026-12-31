set_option autoImplicit false

namespace ExprDataSpec

def exprMkAppData (fnData argData : UInt64) : UInt64 :=
  let h0 : UInt32 := fnData.toUInt32
  let k0 : UInt32 := argData.toUInt32 * 0xcc9e2d51
  let k1 : UInt32 := k0 ^^^ (k0 >>> 15)
  let k2 : UInt32 := k1 * 0x1b873593
  let x0 : UInt32 := h0 ^^^ k2
  let x1 : UInt32 := (x0 >>> 19) ||| (x0 <<< 13)
  let x2 : UInt32 := x1 * 5 + 0xe6546b64
  let flags : UInt64 := (fnData ||| argData) &&& 0x00000F0000000000
  let d0 : UInt32 := ((fnData >>> 32) &&& 0xFF).toUInt32
  let d1 : UInt32 := ((argData >>> 32) &&& 0xFF).toUInt32
  let dm : UInt32 := if d0 < d1 then d1 else d0
  let depth : UInt32 := (if dm < 254 then dm else 254) + 1
  let r0 : UInt64 := fnData >>> 44
  let r1 : UInt64 := argData >>> 44
  let range : UInt64 := if r0 < r1 then r1 else r0
  (x2.toUInt64 ||| flags) + (depth.toUInt64 <<< 32) + (range <<< 44)

def exprDataHash (d : UInt64) : UInt64 :=
  d

def exprDataApproxDepth (d : UInt64) : UInt32 :=
  ((d >>> 32) &&& 0xFF).toUInt32

def exprDataLooseBVarRange (d : UInt64) : UInt32 :=
  (d >>> 44).toUInt32

def exprDataHasFVar (d : UInt64) : UInt32 :=
  ((d >>> 40) &&& 1).toUInt32

def exprDataHasExprMVar (d : UInt64) : UInt32 :=
  ((d >>> 41) &&& 1).toUInt32

def exprDataHasLevelMVar (d : UInt64) : UInt32 :=
  ((d >>> 42) &&& 1).toUInt32

def exprDataHasLevelParam (d : UInt64) : UInt32 :=
  ((d >>> 43) &&& 1).toUInt32

/-- `lean_uint32_mix_hash` of `lean.h` (Lean 4.37.1), which `mixHash32` calls. -/
def leanMixHash32 (h k : UInt32) : UInt32 :=
  let k := k * 0xcc9e2d51
  let k := k ^^^ (k >>> 15)
  let k := k * 0x1b873593
  let h := h ^^^ k
  let h := (h <<< 13) ||| (h >>> 19)
  h * 5 + 0xe6546b64

/--
The word of `Expr.Data` (Lean/Expr.lean): hash in bits 0 to 31, depth in 32 to 39, four flags in 40 to 43,
the range of the loose variables from 44 on. A depth above 255 and a range above 2^20 - 1 become the greatest that fits.
-/
def packExprData (hash bvarRange approxDepth : UInt32) (hasFVar hasExprMVar hasLevelMVar hasLevelParam : Bool) : UInt64 :=
  let depth : UInt32 := if approxDepth < 255 then approxDepth else 255
  let range : UInt32 := if bvarRange < 0xFFFFF then bvarRange else 0xFFFFF
  let flag (b : Bool) (bit : UInt64) : UInt64 := if b then 1 <<< bit else 0
  hash.toUInt64 ||| (depth.toUInt64 <<< 32)
    ||| flag hasFVar 40 ||| flag hasExprMVar 41 ||| flag hasLevelMVar 42 ||| flag hasLevelParam 43
    ||| (range.toUInt64 <<< 44)

end ExprDataSpec
