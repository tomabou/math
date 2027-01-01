import FastLDMI.Audit.Peak.Rows
import FastLDMI.Execution.Directory.Probe
import FastLDMI.Blocking.Pipe.Tier.LiteWalk

/-!
# Directory probe in the search for a different label

A zero suppresses both key accesses. For other cells the actual lookup
reads are charged even for the common anchor. The inequality includes
the read of the slot ID before the first lookup.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
open LDMI Micro Arms.Dag Spool Control FastLDMI.Steps
noncomputable section

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {H : Finset I} {i k : I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
variable [Fintype I]

variable (x y : Input I K)

variable {q : Room d}

def foreignKey (ord : I → X) (r : Directory X) (anchor : X) (i : I) :
    Evaluation Bool :=
  let a := x.read i
  if a.value = 0 then ⟨false,a.events ++ [.zero,.branch,.literal]⟩
  else
    let u := Direct.lookup r (ord i)
    let v := Direct.lookup r anchor
    ⟨decide (u.value ≠ v.value),
      a.events ++ [.zero,.branch,.load,.fetch,.load] ++ u.events ++ v.events ++
      [.compare,.store]⟩

theorem foreign_ok (ord : I → X) (r : Directory X) (anchor : X) (i : I) :
    (foreignKey x ord r anchor i).value =
      decide (x.row i ≠ 0 ∧ r.key (ord i) ≠ r.key anchor) ∧
    (foreignKey x ord r anchor i).events.length + 2 ≤ 44 := by
  have h := (x.cost i).trans x.small
  obtain ⟨a,b⟩ := Direct.lookup_ok r (ord i)
  obtain ⟨c,d⟩ := Direct.lookup_ok r anchor
  simp only [foreignKey,Input.value]
  split
  · next g => simp [g]; omega
  next g =>
    simp [g,a,b,c,d]
    have key : Direct.keyCharge = 12 := rfl
    omega

def different (c : Machine I X) (u : Locker q I K) (e : X) (l : List I) :=
  scan c.row (foreignKey x c.ord u.names.table e) l

theorem different_ok (c : Machine I X) (u : Locker q I K) (e : X) :
    Within (different x c u e (entries c.row c.H))
      (seek (Parcel.deck c u e) u.index x.row) := by
  apply scan_ok
  intro i _
  exact foreign_ok x c.ord u.names.table e i

def chooseWeak (c : Machine I X) (A : I → I → K) (y : I → K) : Option I → Input I K
  | none => .direct y
  | some i => .diagonal c.H A i

theorem walk_scan (c : Machine I X) (u : Locker q I K) (e : X)
    (A : I → I → K) (z : I → K) (ps : List (Option I)) :
    Within (different (chooseWeak c A z (ps.headD none)) c u e (entries c.row c.H))
      (seek (Parcel.deck c u e) u.index (weak c A z (ps.headD none))) := by
  cases ps.headD none <;> exact different_ok _ c u e

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
