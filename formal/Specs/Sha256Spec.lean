set_option autoImplicit false

/-
  The word functions of SHA-256, as in FIPS 180-4:
    section 3.2:   SHR^n(x) = x >> n,  ROTR^n(x) = (x >> n) ∨ (x << (w - n)),  with w = 32
    section 4.1.2: (4.2) Ch, (4.3) Maj, (4.4) Σ0, (4.5) Σ1, (4.6) σ0, (4.7) σ1
-/
namespace Sha256Spec

def shr (n x : UInt32) : UInt32 :=
  x >>> n

/-- The standard asks for `0 ≤ n < 32`. Shifts of `UInt32` count modulo 32, so this holds for every `n`; see `rotr_eq_rotateRight`. -/
def rotr (n x : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

def ch (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ (~~~x &&& z)

def maj (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def bigSigma0 (x : UInt32) : UInt32 :=
  rotr 2 x ^^^ rotr 13 x ^^^ rotr 22 x

def bigSigma1 (x : UInt32) : UInt32 :=
  rotr 6 x ^^^ rotr 11 x ^^^ rotr 25 x

def smallSigma0 (x : UInt32) : UInt32 :=
  rotr 7 x ^^^ rotr 18 x ^^^ shr 3 x

def smallSigma1 (x : UInt32) : UInt32 :=
  rotr 17 x ^^^ rotr 19 x ^^^ shr 10 x

end Sha256Spec
