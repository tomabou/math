import NR53.ClimbCost
import NR53.LaunchTrial

/-! A complete moving iteration from a certified digit boundary.
The two signed dictionaries are related by an actual execution. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Launch
open Finset Phase Snapshot Ordinary
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
variable {x : Task F} {c : Fin x.1.pairs → ℤ}

def source (x : Task F) : Ramp F :=
  (board x.1 (run x),x.2.2.1,(run x).2.2.1,(run x).1.2.1)

theorem Starts.source_ok (h : Starts x c) :
    Valid (source x).1 ∧ 0 < (source x).2.2.2.1.1.1.1 := by
  have v : Valid (source x).1 := h.segment.ready.valid.basis
  obtain ⟨o⟩ := v.order
  have y : 2*(roster (source x).1).1.1 + (roster (source x).1).2.1.1 = x.1.rows := o.rows
  have p := h.pos
  change Valid _ ∧ 0 < Ordinary.count (roster (source x).1)
  exact ⟨v,by unfold Ordinary.count rowCount; omega⟩

end NR53.Launch

namespace NR53.Phase.Trial
open Launch Ordinary
variable {F : Type} [Field F] [DecidableEq F]

end NR53.Phase.Trial
