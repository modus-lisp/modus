/-!
# IEEE 754 arithmetic on bit patterns, as SSE2 does it

Binary64 numbers are `UInt64` words (sign, 11 bits of exponent, 52 of fraction).  A finite one is
`± m * 2^e` with natural `m` and integer `e` (`mant`, `expo`), and an operation is the exact result
rounded once, to nearest, ties to even (`pack`): MXCSR's default, with every exception masked and
neither flush-to-zero nor denormals-are-zero.  The NaNs are x86's: an operand that is a NaN comes
back quiet (the first one, if both are), and an invalid operation gives the "real indefinite",
`FFF8000000000000`.

These are definitions to compute with (`fptest` runs them against the CPU); the proofs about the
templates use none of their properties.
-/
namespace Mvmproof.Ieee

def isNeg (w : UInt64) : Bool := 2 ^ 63 ≤ w.toNat
/-- The magnitude's bits: all but the sign. -/
def mag (w : UInt64) : Nat := w.toNat % 2 ^ 63
def infMag : Nat := 0x7FF0000000000000
def isNaN (w : UInt64) : Bool := infMag < mag w
def isInf (w : UInt64) : Bool := mag w == infMag
def isZero (w : UInt64) : Bool := mag w == 0

/-- A finite word is `± mant * 2^expo`. -/
def mant (w : UInt64) : Nat :=
  let f := mag w % 2 ^ 52
  if mag w / 2 ^ 52 = 0 then f else f + 2 ^ 52
def expo (w : UInt64) : Int :=
  let e : Nat := mag w / 2 ^ 52
  if e = 0 then -1074 else (e : Int) - 1075

def signBit (s : Bool) : Nat := if s then 2 ^ 63 else 0
def ofMag (s : Bool) (m : Nat) : UInt64 := UInt64.ofNat (signBit s + m)
def inf (s : Bool) : UInt64 := ofMag s infMag
/-- The indefinite NaN. -/
def indef : UInt64 := 0xFFF8000000000000
def quiet (w : UInt64) : UInt64 := w ||| 0x0008000000000000

/-- `m / 2^k`, to nearest, ties to even. -/
def shiftRound (m k : Nat) : Nat :=
  let q := m / 2 ^ k
  let r := m % 2 ^ k
  if 2 ^ k < 2 * r ∨ (2 * r = 2 ^ k ∧ q % 2 = 1) then q + 1 else q

/-- `± m * 2^e` rounded to `p` bits with no exponent under `lo` (that of the last bit), as
(the rounded integer, its exponent). -/
def roundTo (p : Nat) (lo : Int) (m : Nat) (e : Int) : Nat × Int :=
  let len := if m = 0 then 0 else m.log2 + 1
  let t := max (e + len - p) lo
  if t ≤ e then (m * 2 ^ (e - t).toNat, t) else (shiftRound m (t - e).toNat, t)

/-- `± m * 2^e` as a double.  The exponent field and the fraction are one number: a fraction that
rounds up to 2^53 carries into the exponent. -/
def pack (s : Bool) (m : Nat) (e : Int) : UInt64 :=
  let (q, t) := roundTo 53 (-1074) m e
  let b := if q < 2 ^ 52 then q else (t + 1074).toNat * 2 ^ 52 + q
  ofMag s (min b infMag)

/-- The NaN an operation on `a`, `b` gives, if one of them is one. -/
def nan2 (a b : UInt64) (k : UInt64) : UInt64 := if isNaN a then quiet a else if isNaN b then quiet b else k

def ival (w : UInt64) : Int := if isNeg w then -(mant w : Int) else mant w

def add (a b : UInt64) : UInt64 :=
  nan2 a b <|
    if isInf a then (if isInf b ∧ isNeg a ≠ isNeg b then indef else a)
    else if isInf b then b
    else
      let e := min (expo a) (expo b)
      let n := ival a * 2 ^ (expo a - e).toNat + ival b * 2 ^ (expo b - e).toNat
      -- an exact zero is +0, but for -0 + -0
      if n = 0 then ofMag (isNeg a && isNeg b) 0 else pack (n < 0) n.natAbs e

def neg (w : UInt64) : UInt64 := ofMag (!isNeg w) (mag w)

def sub (a b : UInt64) : UInt64 := nan2 a b (add a (neg b))

def mul (a b : UInt64) : UInt64 :=
  let s := isNeg a != isNeg b
  nan2 a b <|
    if isInf a ∨ isInf b then (if isZero a ∨ isZero b then indef else inf s)
    else pack s (mant a * mant b) (expo a + expo b)

/-- The quotient to at least 55 bits, the lowest one set when it is not exact. -/
def div (a b : UInt64) : UInt64 :=
  let s := isNeg a != isNeg b
  nan2 a b <|
    if isInf a then (if isInf b then indef else inf s)
    else if isInf b then ofMag s 0
    else if isZero b then (if isZero a then indef else inf s)
    else
      let n := mant a * 2 ^ 110
      let d := mant b
      pack s (2 * (n / d) + if n % d = 0 then 0 else 1) (expo a - expo b - 111)

/-- `a < b`, `a ≤ b`: false when one is a NaN; the two zeros are equal. -/
def key (w : UInt64) : Int := if isNeg w then -(mag w : Int) else mag w
def lt (a b : UInt64) : Bool := !isNaN a && !isNaN b && decide (key a < key b)
def le (a b : UInt64) : Bool := !isNaN a && !isNaN b && decide (key a ≤ key b)

/-- A signed 64-bit integer as a double. -/
def ofInt (i : Int) : UInt64 := if i = 0 then 0 else pack (i < 0) i.natAbs 0

/-- `w &&& 2^63-1`: the sign cleared, a NaN's too. -/
def abs (w : UInt64) : UInt64 := w &&& 0x7FFFFFFFFFFFFFFF

/-- `cvttsd2si`: toward zero; what does not fit 64 bits signed, and a NaN, give the "integer
indefinite", `8000000000000000`. -/
def toInt (w : UInt64) : UInt64 :=
  if isNaN w ∨ isInf w then 0x8000000000000000
  else
    let n := if 0 ≤ expo w then mant w * 2 ^ (expo w).toNat else mant w / 2 ^ (-expo w).toNat
    if n < 2 ^ 63 then (if isNeg w then 0 - UInt64.ofNat n else UInt64.ofNat n) else 0x8000000000000000

/-! ## Singles

Binary32 numbers are `UInt32` words: sign, 8 bits of exponent, 23 of fraction. -/

/-- `cvtsd2ss`: a double rounded to a single.  A NaN keeps its sign and its top 22 payload bits,
and is quiet. -/
def toSingle (w : UInt64) : UInt32 :=
  let s := if isNeg w then 2 ^ 31 else 0
  UInt32.ofNat <| s +
    if isNaN w then 0x7FC00000 + mag w / 2 ^ 29 % 2 ^ 22
    else if isInf w then 0x7F800000
    else
      let (q, t) := roundTo 24 (-149) (mant w) (expo w)
      min (if q < 2 ^ 23 then q else (t + 149).toNat * 2 ^ 23 + q) 0x7F800000

/-- `cvtss2sd`: a single as a double, exact; a NaN comes back quiet. -/
def ofSingle (w : UInt32) : UInt64 :=
  let s := decide (2 ^ 31 ≤ w.toNat)
  let m : Nat := w.toNat % 2 ^ 31
  let e : Nat := m / 2 ^ 23
  let f : Nat := m % 2 ^ 23
  if 0x7F800000 < m then ofMag s (0x7FF8000000000000 + f % 2 ^ 22 * 2 ^ 29)
  else if m = 0x7F800000 then inf s
  else if e = 0 then pack s f (-149) else pack s (f + 2 ^ 23) ((e : Int) - 150)

/-- The integer square root of a number under `2^176`, bit by bit. -/
def isqrt (n : Nat) : Nat :=
  (List.range 88).reverse.foldl (fun r k => if (r + 2 ^ k) * (r + 2 ^ k) ≤ n then r + 2 ^ k else r) 0

/-- `sqrtsd`.  The root to at least 60 bits, the lowest one set when it is not exact. -/
def sqrt (w : UInt64) : UInt64 :=
  if isNaN w then quiet w
  else if isZero w then w
  else if isNeg w then indef
  else if isInf w then w
  else
    -- an even exponent
    let odd := (expo w % 2).toNat
    let n := mant w * 2 ^ (120 + odd)
    let r := isqrt n
    pack false (2 * r + if r * r = n then 0 else 1) ((expo w - odd - 120) / 2 - 1)

end Mvmproof.Ieee
