import NR15.Flag.PaleSteps
import NR15.Flag.PaleFork
import NR15.Flag.FringeFlow

/-! Compile all pale pairs together. Each occurrence stores two
coordinates, a normalized price and a link to an old support. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale.Batch
open NR53 NR15.Run Finset NR15.Root.DNS NR15.Root.DNS.RangeCheck Bundle Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {L : Type} [DecidableEq L] {N i j n m a k : ℕ}
    {ι : Type} {T : ι → ℝ}
    {d D : Ledger F N L}


abbrev PairData (F : Type) := Counter.Lines F × (ℕ × ℕ × ℕ) × ℤ × ℤ × ℤ
abbrev Input (F : Type) :=
  (Counter.Handle × ℕ × Mem (PairData F)) × (ℤ × ℤ) × ℕ × TagTree.Array
abbrev Fix (F : Type) := (F × F) × ℕ × ℕ
abbrev Items (F : Type) := Mem (Emitted F × Emitted F)
abbrev Summary (F : Type) := Input F × Items F
abbrev Output (F : Type) := (Packet × TagTree.Array) × Mem (Fix F)

def handle (x : Input F) := x.1.1
def pairs (x : Input F) := x.1.2.1
def width (x : Input F) := 2 * pairs x
def row (x : Input F) := x.1.2.2
def seat (x : Input F) := x.2.1.1
def exitPrice (x : Input F) := x.2.1.2
def base (x : Input F) := x.2.2.1
def old (x : Input F) := x.2.2.2
def widthOf (x : Input F) := (Counter.active (handle x)).1
def empty : Emitted F := (0,0,0)
def list (x : Input F) : Items F :=
  tab (empty,empty) (pairs x) (fun i =>
    Counter.emit (Counter.ready (handle x),(row x i).1))
def bundle (x : Input F) : Summary F := (x,list x)
def read (s : Summary F) (i : ℕ) :=
  if i%2 = 0 then (s.2 (i/2)).1 else (s.2 (i/2)).2
def field (s : Summary F) (i : ℕ) := row s.1 (i/2)
def serial (s : Summary F) (i : ℕ) := (field s i).2.1.2.2
def code (s : Summary F) (i : ℕ) : Fix F :=
  ((read s i).2,(field s i).2.1.1,(field s i).2.1.2.1)
def price (s : Summary F) (i : ℕ) :=
  let y := (field s i).2.2
  (if (read s i).2.1 = 0 then y.2.1 else y.2.2) + y.1
def codes (s : Summary F) := tab ((0,0),0,0) (width s.1) (code s)
def rates (s : Summary F) := tab 0 (width s.1) (price s)
def tree (s : Summary F) := scatter (width s.1) (fun i => base s.1+i)
  (fun i => Counter.Fork.form (handle s.1) (read s i).1 (serial s i)) (old s.1)
def install (s : Summary F) : Fringe.Input :=
  (((handle s.1).1,base s.1,width s.1),(seat s.1,exitPrice s.1),rates s)
def output (s : Summary F) : Output F :=
  ((Fringe.finish (install s),tree s),codes s)
def run (x : Input F) := output (bundle x)

variable {s : Summary F}

theorem keeps (s : Summary F) : TagTree.Agrees (old s.1) (tree s) (base s.1) :=
  fun _ t => scatter_off (fun i _ => (t.trans_le (Nat.le_add_right _ _)).ne)

theorem appended (t : i < width s.1) : tree s (base s.1+i) =
    Counter.Fork.form (handle s.1) (read s i).1 (serial s i) :=
  scatter_on (dest:=fun i => base s.1+i)
    (f:=fun i => Counter.Fork.form (handle s.1) (read s i).1 (serial s i))
    t fun _ _ e => by rw [Nat.add_left_cancel e]

end NR15.Flag.Ordered.Pale.Batch

