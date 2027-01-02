import NR15.Chart.Mark
import NR15.Digit.Launch
import NR15.Root.Observation

/-!
One numerical frame. All three components of the ledger are stored in
the input's pair order. The row tree has constant capacity throughout
the digit. The indexed cabinet is shared with the recovery code.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Digit
open NR53 NR53.Branched Phase Substitute.Pool
variable {F : Type} [Field F] [DecidableEq F] {r p e : ℕ}
  {A : Mat F r p} {c : Fin p → ℤ} {X : Snapshot r p e}

abbrev Tail := Mem ℤ × Mem (Mem Bool) × Mem ℕ
abbrev Data (F : Type) := Ordinary.Answer × Tail × Surface F × Packing.IndexStack F
abbrev Frame (F : Type) := Data F × Mem Bool × Chart.Marks F

def tree (e : ℕ) (s : Frame F) : TreeData := (e,s.1.2.1)
def view (r p e : ℕ) (s : Frame F) : Snapshot r p e :=
  ⟨chosen p s.1.1.1,chosen r s.1.1.2,chosen p s.2.1,
    readTree r (tree e s),Forest.count (tree e s)+1⟩
def height (s : Frame F) := s.1.2.2.1.1.1.1.1.1.2
def width (s : Frame F) := s.1.2.2.1.1.1.1.1.1.1

structure Stored (A : Mat F r p) (c : Fin p → ℤ) (X : Snapshot r p e) (s : Frame F) : Prop where
  read : view r p e s = X
  full : Full A (markedCost c X.marks) X.dual X.chosen X.live s.1.1 s.1.2.2.1 s.1.2.2.2
  ordered : anchored s.1.2.2.1.1
  sides : Chart.Sides X.chosen s.1.2.2.1
  tracks : Chart.Tracks A X.chosen X.live s.1.2.2.1 s.2.2
  rows : height s ≤ 2*r
  span : width s ≤ 2*(p+r)

structure Opened (A : Mat F r p) (c : Fin p → ℤ) (X : Snapshot r p e) (s : Frame F) : Prop
    extends Stored A c X s where
  prepared : Snapshot.Prepared A c X
  unique : Root.NoNeutral A (markedCost c X.marks) X.dual X.chosen X.live

structure Settled (A : Mat F r p) (c : Fin p → ℤ) (X : Snapshot r p e) (s : Frame F) : Prop
    extends Opened A c X s where
  ready : Snapshot.Ready A c X

def weights (s : Frame F) (x : Input F) :=
  tab 0 x.pairs fun i => x.2.2 i - if s.2.1 i then 4 else 0

namespace Stage
variable (t : Stage F)
abbrev Snapshot (t : Stage F) := NR53.Snapshot t.rows t.pairs t.a.2.2.2.1
def read (t : Stage F) (s : Frame F) : t.Snapshot := view t.rows t.pairs t.a.2.2.2.1 s
abbrev state (s : Frame F) := (t.task,s)

theorem charge_diff (c : Fin p → ℤ) (z : Mem Bool) (i : Fin p) :
    markedCost c ∅ i - (if z i.val then 4 else 0) = markedCost c (chosen p z) i := by
  by_cases g : z i.val = true <;> simp [markedCost,workCost,mark,g]

theorem read_charge (s : Frame F) (i : Fin t.pairs) :
    weights s t.array i.val = markedCost t.charge (t.read s).marks i := by
  rw [weights,tab_in _ _ (show i.val < t.array.pairs from i.isLt)]
  change t.array.weight i - _ = _
  rw [t.work]
  exact charge_diff t.charge s.2.1 i

end Stage
end NR15.Digit
