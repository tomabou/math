import NR53.MartinPosition
import NR53.EntryReadBill

/-! Each stop pays for its messages, the sparse test, and the registrations charged by the control algorithm. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track.Incremental
open Finset Front Front.Look Front.Look.ScanEnv Front.Look.ScanEnv.Initial
open Skew Skew.Hubs Wedge Reserve Reserve.Strand Front.Archive.Wide
variable {F X : Type} [Field F] [DecidableEq F]
  {a : Track F} {I : Type*} {T : I → ℝ} {n k i j N : ℕ}
  {s : Front.Archive.Wide.Seed F} {x : Cabinet F}
  {U H : Type} [Fintype U] {D : Family F (Fin a.wide) U}
  {R : Hubs D H} {P : H → FamilyOut F (Fin a.wide)}
  {w : Look R a.start P} {A : PriceIndex} {v : Continuation F}
open Front.Pulse.Journal

def Process.budgetAt (z : Process F) (j : ℕ) :=
  (z.record j).1 + Stream.bill z.a.wide z.a.capacity (z.record j) + 1 +
    43000*((z.record j).1 + ratePairs z.a.wide (z.a.states j) + 1)*(logFactor z.a.wide+1)^2 *
      unitPrice z.a.wide z.level z.a.capacity

end NR53.Phys.Uncut.Timeline.Track.Incremental
