import NR15.Root.PayEnclose

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)
variable {F : Type} [Field F] [DecidableEq F]

/-- Arrays emitted by the last traversal of a local board. -/
abbrev Drop (F : Type) := ((Pack F × Mem Index.Receipt × Mem (ℕ × ℕ)) × ℕ) ×
    (DNS.Stack × Mem ℕ) × (Mem ℕ × Grid F) × Leads F × Mem DNS.Stack
def dropoff (B : Pack F) (r : Mem Index.Receipt) (p : Mem (ℕ × ℕ)) (n : ℕ)
    (g : DNS.Stack) (o m : Mem ℕ) (L : Grid F) (c : Leads F) (E : Mem DNS.Stack) :
    Drop F := (((B,r,p),n),(g,o),(m,L),c,E)
def bp (w : Drop F) := w.1.1.1
def events (w : Drop F) := w.1.1.2.1
def reqs (w : Drop F) := w.1.1.2.2
def rounds (w : Drop F) := w.1.2
def tall (w : Drop F) := w.2.1.1
def firstAt (w : Drop F) := w.2.1.2
def prep (w : Drop F) := w.2.2.2.1
def docs (w : Drop F) := w.2.2.2.2

def limited (w : Drop F) := medals (bp w) (tall w)
  (prizes (bp w) (events w) (firstAt w) (reqs w) (rounds w))
  (labels (bp w) (docs w) (size (bp w)))

abbrev Package (F : Type) := Wires.Flagged F × Wires.Formula F
def send (w : Drop F) : Package F :=
  (enclose (prep w) (limited w),formula (events w) (firstAt w) w.2.2.1.1 w.2.2.1.2)

structure Printable (w : Drop F) (b : ℕ) : Prop where
  cold : Cold (tall w) (firstAt w)
  out : (tall w).1 ≤ b
  length : 1+rounds w+(high (bp w)-low (bp w))+size (bp w) ≤ b
  paper : ∃ n, Sizes (bp w) (docs w) n ∧ size (bp w)*(n+1) ≤ b
  total : (Wires.complete (limited w).1).1.1 ≤ b
  restricted : (Wires.restricted (limited w).1).1.1 ≤ b
  short : (Wires.plain (limited w)).1.1 ≤ b
  block : (Wires.dense (limited w)).1.1 ≤ b
  run : (tally F).cycle.Runs ((w.1.1,rounds w),page w.1.1 0)
    (page w.1.1 (rounds w)) (1+rounds w+(high (bp w)-low (bp w))+size (bp w))

end NR15.Root.Loom
