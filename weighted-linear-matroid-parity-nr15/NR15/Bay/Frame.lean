import NR15.Bay.Case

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

namespace Case
variable (w : Case x)
abbrev hit := Shoal.hits (Branched.layout w.τ) (axis x) (alloc x)
abbrev source := Shoal.source w.τ (field x) (matrix x) (axis x) (alloc x) (scale₁ x) (limit x)

theorem frame :
    Regrade.Frame w.τ (t₁ x).array.matrix (t₁ x).charge (cash x).dual (reply x)
      (poi x) (rank₁ x) (axis x) (alloc x) (labels x) (field x) (matrix x) w.K w.M :=
  ⟨⟨_,_,w.e.job⟩,w.e.outside,w.e.history,
    Shoal.thick w.e.job.proper w.e.job.ordered (Mast.clean (x.v.marked.permitted x.correct))⟩

theorem label : Handoff.Marked w.hit (mask x) :=
  Shoal.labeled w.e.job.holds.names (fun _ => by simp [live,NR53.Substitute.Pool.chosen])

theorem index : Regrade.Indexed (wide₁ x) (field x) (matrix x) w.hit :=
  Cone.pivotOn x.v.marked x.correct x.valid.clean x.valid.canonical x.valid.distinct
    _ rfl w.e.job.holds.names w.e.job.proper
end Case

theorem advance (x : Attempt F c) :
    Meter.tall (scale₁ x) (limit x) (poles (ground x)) ∧
      Glide.load (t₁ x) (ground x) (turn₁ x) ≤ x.v.load +
        Current.penalty x.v.scale (Digit.width (s₁ x)) (16*threshold (t₁ x) x.v.j) (2*x.count) := by
  have p := Pier.pivot x.v.marked x.correct x.valid.clean x.valid.canonical x.valid.distinct
    x.valid.tall (Item.press x (show (0:ℝ) < 1 by norm_num)) (Item.room x)
  refine ⟨Pier.smaller (t:=t₁ x) (j:=turn₁ x) (saved x) ?_,p.2⟩
  intro i
  refine (p.1 i).trans ?_
  unfold threshold turn₁ t₁
  omega

end NR15.Bay
