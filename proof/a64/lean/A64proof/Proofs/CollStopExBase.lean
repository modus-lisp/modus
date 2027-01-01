import A64proof.Safs
import A64proof.Proofs.CollStopMoved
import A64proof.Proofs.CollExCode
import A64proof.Proofs.CollExMem

/-!
# A collection with another thread stopped, used

What `call_stopped` asks can be so, all at once: here is a machine, the image's words around it.  The first thread collects its space; thread 1 is stopped.  The caller has a cons, a vector that is its CAR and that holds the cons, and a
string that the vector holds.  Thread 1 has the string as a value in its window, the vector as a binding, and on its stack a vector in the lock arena, which holds the cons: no one else points to that one.
A piece that was carved out for it has a vector with another cons of the space, that only it points to.
The space is full: the last of its objects, a cons that no one points to, ends where the space does, and what there is, with the arena, is more than the other space holds.  There is room for those that can be got at (`G.live`).
-/
namespace A64proof.Gcr.UseS
open Mvmproof A64proof A64proof.Gcr
open A64proof.Gcr.Use (mm pad sp κ)
attribute [local instance] anyLoc

/-- For what is decided. -/
macro "dc" : tactic => `(tactic| (only_goal; decide +kernel +revert))

/-- The objects that can be got at. -/
def lvl : List Nat := [0x2000001000, 0x2000001010, 0x2000001030, 0x2000001050, 0x2070000000]
/-- The arena is 64 KB. -/
def G : Geo := { Use.G with lb := 0x2070010000, live := fun x => x ∈ lvl }

/-- The collector's words; what no run gets to is left out. -/
def code : List UInt32 := trampW :: (pad 1278 scanW ++ (entAW ++ (cmW ++ (entIW ++ (bakW ++ (pad 40 entBW ++ (clkW9 :: (entCW ++ (pad 26 stpAW ++ (pad 65 stpBW ++ (stpCW ++ (pad 102 entDW ++ (rootW ++
  (recW ++ (arnW.take 4 ++ (wkBW ++ (pad 361 gapW ++ (pad 193 loopW ++ (pad 184 finAW ++ (pad 54 finBW ++ (pad 329 finCW ++ (finDW ++ (clkW9 :: (finEW ++ (evaW ++ (pad 34 relW ++ (popW ++ finFW)))))))))))))))))))))))))))

/-- The thread table, its part with the records, and where the band is that has the pieces and the arena; thread 1's window. -/
def daN : Nat := 0x30000000
def tbN : Nat := 0x30013000
def acN : Nat := 0x31000000
def wnN : Nat := 0x200000

/-- Memory at the call: these words, and 0 elsewhere.  The collector's own hold twice the number. -/
def ws : List (Nat × Nat) := [(0x10000040, 2 * 0x2000000400), (0x10000048, 2 * 0x2038000000), (0x10000050, 2 * 0x37FFFC00), (0x10000058, 2 * 0x7FFC736FC140), (0x10000060, 6),
  (0x10000E00, 2 * 0x2000000400), (0x10000E18, 2 * 0x2071071000), (0x10000E40, 2 * 0x2072055000),
  -- the objects: a cons, a vector, a string, another cons, one that no one points to; one in the arena, one in the piece; and their marks
  (0x2000001000, 0x2000001019), (0x2000001008, 10),
  (0x2000001010, 0x232), (0x2000001018, 0), (0x2000001020, 0x2000001001), (0x2000001028, 0x2000001039),
  (0x2000001030, 0x231), (0x2000001038, 0), (0x2000001040, 0x2000001001), (0x2000001048, 14),
  (0x2000001050, 0x2000001039), (0x2000001058, 22),
  (0x2037FFFFF0, 0x2000001001), (0x2037FFFFF8, 34),
  (0x2070000000, 0x232), (0x2070000008, 0), (0x2070000010, 0x2000001001), (0x2070000018, 26),
  (0x2070800000, 0x232), (0x2070800008, 0), (0x2070800010, 0x2000001051), (0x2070800018, 30),
  (0x2071071018, 0x2B), (0x2072055018, 0x21), (0x2071E70FF8, 1), (0x2071E80FF8, 1), (0x2071770FF0, 0x8000000000000000), (0x2072754FF0, 0x8000000000000000),
  -- the caller's stack; two values; a fixed root; its window with one binding
  (0x7FFC736FC130, 0x2000001019), (0x7FFC736FC138, 10), (0x10000090, 4), (0x10000098, 0x2000001039), (0x10000080, 0x2000001001), (0x10000D60, 0x100000), (0x10100C58, 2), (0x10100C78, 0x2000001019),
  -- threads have been started; the table is in use; the CPU's block, its number, and the space's block in the list by that number
  (0x10000FF8, 1), (0x10000DA8, daN), (0x30013050, 1), (0x1000FFE8, 0x10300000), (0x10300010, 0), (0x10000F08, 0x10000040),
  -- the band; one piece has been carved out, and is in use for 32 bytes; the arena, too
  (0x30013058, acN), (0x30013060, 1), (0x3100A000, 2 * 0x2070800000), (0x3100A030, 2 * 0x2070800020), (0x3100BC00, 0x2070000000), (0x3100BC08, 0x2070010000),
  -- the caller's record: it runs, and its stack begins there; and thread 1's: its window, that it is stopped, its SP, and where its stack begins
  (0x30013168, 3), (0x30013178, 0x7FFC736FC140), (0x300131B8, wnN), (0x300131E8, 1), (0x300131F0, 0x30100000), (0x300131F8, 0x30100020),
  -- its stack; its window with one value and one binding
  (0x30100000, 8), (0x30100008, 0x2070000009), (0x30100010, 0x1F00000), (0x30100018, 0x2000001001), (0x10200090, 4), (0x10200098, 0x2000001039), (0x10200C58, 2), (0x10200C78, 0x2000001019)]

/-- At the call.  x10 has the cons, x24 and x25 are the space's end, x28 the collector, x30 the way back. -/
def m : A64proof.A := { @Use.m ⟨false⟩ with
  reg := fun i => if i = 10 then 0x2000001001 else if i = 18 then 0x55 else if i = 24 then 0x2038000000 else if i = 25 then 0x2038000000 else if i = 28 then UInt64.ofNat (Use.A - 4) else if i = 30 then 0x1F00000 else 6
  mem := mm ws
  tp := 0 }

/-- What the entry writes: the registers, and three words of its own. -/
def nw : List (Nat × Nat) := [(sp + 16, 0), (0x10005628, 1), (0x10000EE0, 1), (0x1000FF00, 2000)] ++ (List.range 28).map fun i => (sp + (if i < 18 then 64 + 8 * i else 72 + 8 * i), (m.reg (frO.getD i 0)).toNat)
def N : Nat → UInt8 := mm (nw ++ ws)
/-- And what it writes to stop the others, the last first. -/
def sw : List (Nat × Nat) := [(0x30013088, 0x2070010000), (0x30013080, 0x2070000000), (0x30013088, 0), (0x300130C0, 0), (sp + 24, 16), (sp + 16, 1), (0x10000FC8, 2), (sp + 8, 2), (sp, tbN)]
def M : Nat → UInt8 := mm (sw ++ (nw ++ ws))

/-- What is read and stays. -/
def kl : List (Nat × Nat) := [(0x30013080, 16), (0x10000040, 48), (0x10000090, 8), (0x10000C88, 8), (0x10000CC8, 8), (0x10000D60, 8), (0x10000DA8, 8), (0x10000E00, 8), (0x10000E18, 8), (0x10000E40, 8),
  (0x10000EE0, 8), (0x10000EF0, 8), (0x10000F08, 8), (0x10000FC8, 8), (0x10000FF8, 8), (0x10005628, 16), (0x1000FF00, 48), (0x10100C58, 16), (0x1000FFE8, 8), (0x10300010, 8),
  (0x30013058, 16), (0x300130C8, 8), (0x30013178, 8), (0x300131B8, 8), (0x300131F0, 16), (0x10200090, 8), (0x10200C58, 16), (0x3100A000, 8), (0x3100A030, 8), (0x2070800000, 8)] ++ (List.range 16).map fun k => (0x30013168 + 128 * k, 8)
/-- The roots: the caller's, and thread 1's. -/
def dl : List Nat := (List.range 40).map (sp + 8 * ·) ++ fixR ++ [0x10000098, 0x10100C78] ++ [0x30100000, 0x30100008, 0x30100010, 0x30100018, 0x10200098, 0x10200C78, 0x2070800010, 0x2070800018]

/-- The piece's one object; the arena's are not looked at one after the other, for it is emptied. -/
def PL (_ : Nat) : List Ob := [⟨0x2070800000, 0x2070800000, 32, false⟩]

def C0 : Rcx where
  code := code
  base := Use.A - 4
  A := Use.A
  G := G
  M0 := M
  top := 0x2038000000
  sp := sp
  z := (0, m.q)
  sb := 0x7FFC736FC140
  x18 := 0x55
  K a := ∃ p ∈ kl, p.1 ≤ a ∧ a < p.1 + p.2
  D _ := False
  rb := 0x10000040
  cb := 0x10300000
  cpu := 0
  da := UInt64.ofNat daN
  W c := ∃ j, j < 4 ∧ c = (UInt64.ofNat sp + UInt64.ofNat (24 + 8 * j)).toNat
def C : Rcx := { C0 with D := fun c => C0.RS c ∨ c ∈ fixR ∨ C0.RX c ∨ C0.RB c ∨ C0.W c ∨ C0.Oth PL [] c }
def ac : UInt64 := UInt64.ofNat acN

end A64proof.Gcr.UseS
