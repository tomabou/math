import NR53.SparseUpdateNames
import NR53.StretchAnchor

/-! Prepare the size flags once, in linear time. The cache is unchanged by a clock increment. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.SparseUpdate
open Held.Online Held.Online.Sweep Held.Online.Flex Front.Pulse.Journal
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j r s t w l : ℕ} {b o : Bool} {z y : Held.Frame F}
  {p u : Mem ℕ} {g : Mem Bool} {a : Mem F} {d : Alarm.Record}

open Skew Skew.Hubs Front Front.Look
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → Wedge.FamilyOut F (Fin n)} {x : Cabinet F} {q : Pocket F}
  {σ : Stream.Stamp}
variable (v : Look R x P) (h : Stream.Represents σ x)
include v h

theorem pin (i : Fin n) : Stream.pins σ i.val = (v.guide.stage.pin i).val := by
  rw [h.keys]
  change tab 0 x.1.1.1.1.1.1 (pinAt x.1.1.1.1 (contact x)) i.val = _
  rw [tab_in _ _ (i.isLt.trans_eq v.state.root.data.length.symm)]
  exact v.pin i

end NR53.Phys.Uncut.SparseUpdate
