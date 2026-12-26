import A64proof.Proofs.CollMoved

/-!
# A collection, used

What `coll_call` asks can be so, all at once: here is a machine, the image's words around it.  The spaces are as large and as placed as a running CLI's.  A cons, a vector that is its CAR and
that holds the cons, and a string that the vector holds; pointed to from x10, the caller's stack, an extra value, a fixed root and a binding.  `got`: what the program has afterwards.
-/
namespace A64proof.Gcr.Use
open Mvmproof A64proof A64proof.Gcr
attribute [local instance] anyLoc

def G : Geo where
  pb := 0x2000000400
  pe := 0x2071000000
  b := 0x2071071000
  c := 0x2072055000
  lo := 0x2000000400
  hi := 0x2038000000
  ts := 0x2038000000
  te := 0x206FFFFC00
  la := 0x2070000000
  lb := 0x2070000000

/-- Where the image's `scan_word` is. -/
def A : Nat := 0x2119a0c
def pad (n : Nat) (w : List UInt32) : List UInt32 := w ++ List.replicate (n - w.length) 0
/-- The collector's words; what no run gets to is left out. -/
def code : List UInt32 := trampW :: (pad 1278 scanW ++ (pad 131 entAW ++ (pad 40 entBW ++ (clkW9 :: (pad 156 entCW ++ (pad 102 entDW ++ (pad 418 rootW ++ (pad 361 gapW ++ (pad 193 loopW ++
  (pad 184 finAW ++ (pad 54 finBW ++ (pad 329 finCW ++ (finDW ++ (clkW9 :: (pad 141 finEW ++ finFW)))))))))))))))

/-- The collector's SP; the program's is 304 above. -/
def sp : Nat := 0x7FFC736FC000
/-- Memory at the call: these words, and 0 elsewhere.  The collector's own hold twice the number. -/
def ws : List (Nat × Nat) := [(0x10000040, 2 * 0x2000000400), (0x10000048, 2 * 0x2038000000), (0x10000050, 2 * 0x37FFFC00), (0x10000058, 2 * 0x7FFC736FC140), (0x10000060, 6),
  (0x10000E00, 2 * 0x2000000400), (0x10000E18, 2 * 0x2071071000), (0x10000E40, 2 * 0x2072055000),
  -- the objects and their marks
  (0x2000001000, 0x2000001019), (0x2000001008, 10),
  (0x2000001010, 0x232), (0x2000001018, 0), (0x2000001020, 0x2000001001), (0x2000001028, 0x2000001039),
  (0x2000001030, 0x231), (0x2000001038, 0), (0x2000001040, 0x2000001001), (0x2000001048, 14),
  (0x2071071018, 0xB), (0x2072055018, 1),
  -- the caller's stack; two values; a fixed root; the first thread's window with one binding
  (0x7FFC736FC130, 0x2000001019), (0x7FFC736FC138, 10), (0x10000090, 4), (0x10000098, 0x2000001039), (0x10000080, 0x2000001001),
  (0x10000D60, 0x100000), (0x10100C58, 2), (0x10100C78, 0x2000001019)]
def mm (l : List (Nat × Nat)) (a : Nat) : UInt8 := match l.find? fun p => p.1 ≤ a ∧ a < p.1 + 8 with
  | some p => UInt8.ofNat (p.2 / 256 ^ (a - p.1))
  | none => 0

/-- At the call.  x10 has the cons, x24 is where the next object would be, x28 the collector, x30 the way back. -/
def m : A64proof.A where
  pc := UInt64.ofNat (A - 4)
  reg i := if i = 10 then 0x2000001001 else if i = 18 then 0x55 else if i = 24 then 0x2000001050 else if i = 25 then 0x2037000000 else if i = 28 then UInt64.ofNat (A - 4) else if i = 30 then 0x1F00000 else 6
  sp := UInt64.ofNat sp + 304
  n := false
  z := false
  c := false
  v := false
  mem := mm ws
  tp := 0

/-- The time. -/
def κ (_ : Nat) : Ans := { ret := 1000 }

/-- What the entry writes: the registers, and three words of its own. -/
def nw : List (Nat × Nat) := [(sp + 16, 0), (0x10005628, 1), (0x10000EE0, 1), (0x1000FF00, 2000)] ++ (List.range 28).map fun i => (sp + (if i < 18 then 64 + 8 * i else 72 + 8 * i), (m.reg (frO.getD i 0)).toNat)
def M : Nat → UInt8 := mm (nw ++ ws)

/-- What is read and stays. -/
def kl : List (Nat × Nat) := [(0x13080, 16), (0x10000040, 48), (0x10000090, 8), (0x10000C88, 8), (0x10000CC8, 8), (0x10000D60, 8), (0x10000DA8, 8), (0x10000E00, 8), (0x10000E18, 8), (0x10000E40, 8),
  (0x10000EE0, 8), (0x10000EF0, 8), (0x10000F08, 8), (0x10000FC8, 8), (0x10000FF8, 8), (0x10005628, 16), (0x1000FF00, 48), (0x10100C58, 16)]
/-- The roots. -/
def dl : List Nat := (List.range 40).map (sp + 8 * ·) ++ fixR ++ [0x10000098, 0x10100C78]

def C0 : Rcx where
  code := code
  base := A - 4
  A := A
  G := G
  M0 := M
  top := 0x2000001050
  sp := sp
  z := (0, m.q)
  sb := 0x7FFC736FC140
  x18 := 0x55
  K a := ∃ p ∈ kl, p.1 ≤ a ∧ a < p.1 + p.2
  D _ := False
def C : Rcx := { C0 with D := fun c => C0.RS c ∨ c ∈ fixR ∨ C0.RX c ∨ C0.RB c }

end A64proof.Gcr.Use
