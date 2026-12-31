import NR53.RefillCell
import NR53.IndexSeed
import NR53.BindPages

/-! Build all the persistent slots in a single outer pass over the positive records. Only single axis cells and pointers are written in the inner scans. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch
open Matrix Finset Skew Wedge Front Phys Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m : ℕ}
  {x : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}

section

abbrev State (F : Type) := Mem (Refill.Cell F) × IndexStack F
abbrev Step (F : Type) := (Refill.File F × ℕ) × State F
abbrev Init (F : Type) := Refill.File F × ℕ × Mem ℕ

def blank (F : Type) [Field F] : Refill.Cell F := (0,0,blankPile F)

def start (x : Refill.File F) (p : ℕ) (tip : Mem ℕ) : State F :=
  (tab (blank F) x.width x.seed,IndexStack.seed F x.width p x.root tip)

namespace Step
variable (z : Step F)

abbrev len := z.1.1.width
abbrev flag := z.1.1.flags z.1.2
abbrev pin := z.flag.1
abbrev yes := z.flag.2.2.2.2
abbrev depth (i : ℕ) := (z.2.1 i).2.2.2.1
abbrev slot (i : ℕ) := z.2.2.2.1 i (z.depth i)
abbrev value (i : ℕ) := (z.2.1 i).2.1

def ledger : Ledger F :=
  (z.2.2.1,tab vacantSlot z.len z.slot,z.2.2.2.2)

def layout : LayoutData :=
  ((z.len,z.1.1.rows),tab 0 z.len (fun i => if z.yes i then (z.2.1 i).1 else z.1.1.root i),
    tab 0 z.len (fun i => if z.yes i then z.pin else i),
    tab false z.len (fun i => (z.slot i).head.1))

def row : Mem F := tab 0 z.len (fun i =>
  if z.value z.pin = z.value i then z.1.1.vectors z.1.2 i else 0)

def entry : MapData F :=
  (((0,0),fun _ => 0,fun _ _ => 0,z.row),
    (fun _ => (false,0,0)),(fun _ => 0),fun _ => ((z.pin,1,true),0,0,0))

def bind : Packing.Bind F :=
  (Survey.counts z.layout,z.ledger,z.entry,tab 0 z.len z.value,z.1.1.blocks z.1.2)

def install (l : Ledger F) : IndexStack F :=
  (l.1,tab (fun _ => vacantSlot) z.len (fun i =>
    store (z.2.2.2.1 i) (z.depth i+1) (l.2.1 i)),l.2.2)

def next : State F :=
  (tab (blank F) z.len (fun i => z.1.1.write i z.1.2 (z.2.1 i)),z.install z.bind.result)

end Step

def run (x : Refill.File F) (p : ℕ) (tip : Mem ℕ) :=
  scan (start x p tip) (fun o v => Step.next ((x,o),v))

def rebuild (x : Refill.File F) (p : ℕ) (tip : Mem ℕ) :=
  (run x p tip x.count).2

end

end NR53.Branched.Restitch
