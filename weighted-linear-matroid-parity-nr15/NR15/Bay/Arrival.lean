import NR15.Bay.Seat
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

namespace Return
variable (a : Return δ k x)
open NR15.Root.High.Logbook
theorem weights :
    MeasuredBy (wide₁ x) a.b.state (Branched.start a.hub 0) := by
  obtain ⟨C,π,f⟩ := a.q.z.e.filed
  exact arrival_measure a.r.receipt f a.r.file.reader a.posted

theorem tall :
    Meter.tall (Glide.scale (t₁ x) a.frame (turn₁ x)) (16*threshold (t₁ x) (turn₁ x)) (poles a.frame) := by
  unfold poles Glide.scale
  rw [a.after.1,a.after.2.1]
  intro i
  exact (a.weights _ i).trans ((a.r.tall i).trans (min_le_left ..))

theorem charge :
    Glide.load (t₁ x) a.frame (turn₁ x) ≤
    Balance.load (scale₁ x) (Ridge.deck (wide₁ x) a.b.state) := by
  unfold Glide.load poles Glide.scale
  rw [a.after.1,a.after.2.1]
  unfold Balance.load Balance.potential Balance.total
  exact Nat.mul_le_mul_left 8
    (sum_le_sum (fun i _ => Nat.mul_le_mul_left (Balance.val (scale₁ x) i) (a.weights (Balance.factor (scale₁ x)) i)))

end Return

end NR15.Bay
