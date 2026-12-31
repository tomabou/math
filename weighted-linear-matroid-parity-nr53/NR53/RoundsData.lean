import NR53.FleetPiece
import NR53.RapidMove

/-! A full numerical state with constant edge capacity. The mask, the prices and the search index have the same origin. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rounds
open Finset Phase Forest Launch Substitute.Pool Packing
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {k : ℕ} {δ : ℝ} {d : Reader F}

section

abbrev Tail := Mem ℤ × Mem (Mem Bool) × Mem ℕ
abbrev State (F : Type) := Ordinary.Answer × Tail × Surface F × IndexStack F

def treeAt (x : Launch.Task F) (s : State F) : TreeData := (x.2.1,s.2.1)
def view (x : Launch.Task F) (s : State F) : Snapshot x.1.rows x.1.pairs x.2.1 :=
  ⟨chosen x.1.pairs s.1.1,chosen x.1.rows s.1.2,∅,readTree x.1.rows (treeAt x s),
    count (treeAt x s)+1⟩

def init (x : Launch.Task F) : State F :=
  let u := Launch.prepare x
  (u.1,u.2.2.2,fieldAt x,prepareLedger x.1.pairs (fieldAt x))

structure Invariant (x : Launch.Task F) (c : Fin x.1.pairs → ℤ) (s : State F) : Prop where
  ready : Snapshot.Ready x.1.matrix c (view x s)
  path : ∃ b, Snapshot.Prefix x.1.matrix c (Launch.start x) (view x s) b
  full : Full x.1.matrix x.1.weight (view x s).dual (view x s).chosen (view x s).live
    s.1 s.2.2.1 s.2.2.2
  ordered : anchored s.2.2.1.1

theorem initial (h : Starts x c) : Invariant x c (init x) :=
  ⟨h.first.1,h.first.2.1,full_init h,anchor_init h⟩

variable {s : State F}

def rows (s : State F) := s.2.2.1.1.1.1.1.1.2
def width (s : State F) := s.2.2.1.1.1.1.1.1.1

def opt (s : State F) : ℕ × ℕ × Bool := (Interval.scale (5*rows s),0,true)

def job (x : Launch.Task F) (s : State F) : Routine F :=
  let z := s.2.2.1
  let r := request x.1.rows x.1.pairs x.1.2.2 (treeAt x s) s.1.2
  ((((r,z.1),z.2.1,z.2.2,s.1),s.2.2.2),opt s)

def settle (x : Launch.Task F) (y : Fleet.Piece F) : State F :=
  let u := y.1.2.2
  let t := (x.2.1,y.1.1.1.1.1.2)
  (u,(simplify x.1.rows u.2 t).2,y.2)

theorem single (x : Launch.Task F) (s : State F) (i : Fin x.1.rows) :
    s.1.2 i.val = true ↔ i ∈ (view x s).live := chosen_iff.symm

end

/-! A fixed loop bound obtained from strict decrease. After the last deletion only the scan for a live unit is performed. -/
section
variable {s : State F} {j : ℕ}
local notation "U" => view x s

def active (x : Launch.Task F) (s : State F) := flagged x.1.rows s.1.2

def cap (x : Launch.Task F) := x.1.rows + x.2.1 + 1

structure Stage (x : Launch.Task F) (c : Fin x.1.pairs → ℤ) (s : State F) (j : ℕ) : Prop
    extends Invariant x c s where
  height : rows s ≤ rows (init x)
  span : width s ≤ width (init x)
  distance : 0 < (view x s).live.card → (view x s).todo + j ≤ cap x

variable (h : Starts x c) (v : Service k δ d) (e : 0 < δ)
include h v e

end

end NR53.Branched.Rounds
