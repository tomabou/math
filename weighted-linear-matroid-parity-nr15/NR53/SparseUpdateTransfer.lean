import NR53.SparseUpdateNames
import NR53.UncutPhases
import NR53.SparseUpdateCache

/-! The unmetered frame update depends only on offsets within the active side and ignores timestamps. Later we account for the separate refresh calls. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.SparseUpdate
open Held.Online Held.Online.Sweep Held.Online.Flex Front.Pulse.Journal
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j r s t w l : ℕ} {b o : Bool} {z y : Held.Frame F}
  {p u : Mem ℕ} {g : Mem Bool} {a : Mem F} {d : Alarm.Record}

/-! If no branch opens then the outgoing shear coefficients vanish and the owner arrays match. After success this also suppresses the next transfer. -/
section
open Skew Skew.Hubs Front Front.Look
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → Wedge.FamilyOut F (Fin n)} {x : Cabinet F} {q : Pocket F}
  {σ : Stream.Stamp}
variable (v : Look R x P) (h : Stream.Represents σ x)

def aligned (σ : Stream.Stamp) (x : Cabinet F) :=
  Stream.pins σ = x.1.1.1.1.2.1

variable (c : EchoCheck.closed (climb x) = true)

include v h c in
theorem next_aligned : aligned (Stream.addTime σ (elapsed x)) (hopBack x) := by
  change Stream.pins σ = (hopBack x).1.1.1.1.2.1
  have r := v.state.root.data
  rw [h.keys,EchoCheck.no_open (r.bound.trans_eq r.length.symm) c]
  rfl

include v h

end

end NR53.Phys.Uncut.SparseUpdate
