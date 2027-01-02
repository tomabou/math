import NR15.Bay.Run
import NR15.Bay.Count
import NR15.Tier.AwRun
import NR15.Regrade.Lift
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

open NR53.Repair.Actual.Forest NR53.Phys.Uncut
namespace Run
variable (q : Run x)

abbrev panel (x : Attempt F c) := 6*block x
abbrev start (x : Attempt F c) := Firth.start (t₁ x) (s₁ x) x.o (block x) x.v.K
abbrev whole := Transmit.whole (hot F) q.group (mask x) (panel x)
  q.floor (matrix x) (start x) (limit x) q.y.2.2

theorem size (x : Attempt F c) : 0 < panel x ∧ 6*rank₁ x ≤ panel x*panel x := by
  have h := (room x).rank
  have w : 0 < block x*block x := by omega

  unfold panel
  rw [mul_mul_mul_comm]
  have : 0 < block x := Nat.pos_of_mul_pos_left w
  constructor <;> omega

theorem read : Bar.PaidRead (wide₁ x) (rank₁ x) (fund x) (block x) 0 q.floor (matrix x) :=
  q.trip.read rfl ((high_pos _).trans (high_le _)) (room x) (initial x) (runs x)

theorem pass :
    Transmit.Pass (hot F) q.group (mask x) q.floor (matrix x)
      (fund x) (panel x) (reach₁ x) (fund x) x.count := by
  have h := (room x).wide
  have v := q.trip.pass (printer F) (hot_solves F) (q.trip.alike q.z.index)
    q.read (show 10*wide₁ x ≤ fund x from by omega)
    (size x).1 le_rfl (size x).2
  rw [switches] at v
  exact v

theorem window :
    Handoff.Twin (rank₁ x) (wide₁ x) (Repair.transport q.D q.u.matrix) q.whole.2.1 ∧
    Mouth.Lists q.whole.2.2 (wide₁ x) (limit x) (Bank.Signals q.D q.u.rows) := by
  have w := (Item.start x (show (0:ℝ) < 1 by norm_num)).partialRead (wide₁ x)
    (Branched.layout q.z.τ) rfl q.z.e.job.holds.names q.z.e.job.proper
  exact q.trip.windowed (printer F) (hot_solves F) (q.trip.alike q.z.index)
    (size x).1 le_rfl (size x).2 (q.trip.lift w) q.lists
end Run

end NR15.Bay
