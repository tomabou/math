import FastLDMI.Audit.Harvest.Spec
import FastLDMI.Execution.Roster.Select
import FastLDMI.Execution.Roster.Reading

/-!
# The harvest method on the installed service alphabet

The first equality fixes both the dependent result type and the
measured operation. The second assertion identifies its result and
the cost of the method word with the output of the same scalar replay.
This includes invalid stores and the branch returning `none`.
-/

namespace FastLDMI.Roster
open Global Global.Concrete Global.Spiral Tier.Emit Numeric.Dynamic
noncomputable section
set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000

variable {K : Type} [Field K] [DecidableEq K] {m i N u : ℕ}
    {d : Global.Label m i} {g : Hardware}

def HarvestPaid (f : Action m i K) : Prop :=
  ∀ X : Arbor.Store (Global.Point m i) K,
    let q := Harvest.Code.run (Global.both m i) (ordinal i) m X
    f .harvest X = ⟨_,q⟩ ∧
      (Audit.HarvestTrace.execute (Global.both m i) (ordinal i) m X).Emits
        q.val (slotFee f (.service .harvest X))

theorem harvest_table (v : g.Valid) (P : Program) (h : Geometry m i N u d)
    (cfg : Margin.Settings) (src : Finder.Tied.Source K) :
    HarvestPaid (table v P h cfg src) :=
  fun X => ⟨rfl,Audit.HarvestTrace.run_exact (Global.both m i) (ordinal i) m X⟩

theorem harvest_action (a : IntegerAlgorithm) (K : Type) [Field K] [DecidableEq K]
    (n x y : ℕ) : HarvestPaid (action a K n x y) := by
  unfold action select
  apply harvest_table

end
end FastLDMI.Roster
