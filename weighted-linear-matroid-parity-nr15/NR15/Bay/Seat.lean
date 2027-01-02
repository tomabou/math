import NR15.Bay.Build
import NR15.Root.HiPrepared
import NR15.Root.HiPivotSites
import NR15.Root.HiUphill
import NR15.Root.HiAfter
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bay

open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
open NR15.Pier NR15.Pier.Item NR15.Root.High.Glide
open NR53.Phys.Reader NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched.Rescan.Renew NR53.Wedge NR53.Phase
variable {x : Attempt F c}


open NR15.Root.High.Logbook

theorem Case.seated (w : Case x) :
    ∃ d : Gap (Fin (wide₁ x)), FrameOn d (field x) w.K ∧
      Covers d (cash x).dual (live x) (poi x).2.2 := by
  obtain ⟨C,π,f⟩ := w.e.filed
  have e : Branched.Full (t₁ x).array.matrix (markedCost (t₁ x).charge
      (NR53.Substitute.Pool.chosen (t₁ x).pairs (axis x))) (cash x).dual (occupied x)
      (live x) (reply x) (warehouse (ground x),matrix x,poi x) (ground x).1.2.2.2 :=
    (saved x).full
  exact Logbook.prepared e f (Logbook.pivot_place x.v.marked x.correct x.valid.place) w.frame

namespace Return
variable (a : Return δ k x)
abbrev hub := warehouse a.frame

theorem arrived :
    ∃ d : Gap (Fin (wide₁ x)), Delivered a.q.z.τ (rank₁ x) d (Restart.convert a.pack).1 ∧
      Covers d (cash x).dual (live x) (poi x).2.2 := by
  obtain ⟨C,π,f⟩ := a.q.z.e.filed
  obtain ⟨d,m,y⟩ := a.q.z.seated
  obtain ⟨M,g,v,h⟩ := Logbook.uphill m a.r a.q.trip.floor.target.place
  exact ⟨d,Logbook.arrival (X:=matrix x) a.r.receipt f g v h a.posted.valid,y⟩

theorem after :
    Digit.width a.frame = wide₁ x ∧ Digit.height a.frame = rank₁ x ∧
    Situated (t₁ x) a.frame := by
  obtain ⟨d,r,y⟩ := a.arrived
  exact ⟨r.size,r.rows,r.place y a.q.z.e.job.holds.names⟩

end Return


end NR15.Bay
