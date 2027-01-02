import NR15.Bay.Return
import NR53.TieLabMidChallengeResult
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

open NR53.Repair.Actual.Forest
abbrev page (x : Attempt F c) :=
  Branched.sheet (t₁ x).rows (t₁ x).pairs (warehouse (ground x)) (poi x)
    (reply x) (reply x) (matrix x)

abbrev occupied (x : Attempt F c) :=
  NR53.Substitute.Pool.chosen (t₁ x).pairs (alloc x)
abbrev prices (x : Attempt F c) := markedCost (t₁ x).charge (occupied x)

namespace Return
variable (a : Return δ k x)
abbrev pack := Feed.repaired (page x) a.board
abbrev new := Feed.result (page x) a.board

theorem posted :
    Feed.Posted (t₁ x).array.matrix (prices x) (cash x).dual (occupied x)
      (live x) (reply x) (page x) a.board (wide₁ x) (rank₁ x) := by
  obtain ⟨C,π,f⟩ := a.q.z.e.filed
  have h := a.q.z.e.job.side
  rw [row_bits,a.q.z.e.job.rows] at h
  exact (a.r.receipt.post f a.q.z.e.colors h).2

theorem complete :
    Branched.Full (t₁ x).array.matrix (prices x) (cash x).dual (occupied x)
      (live x) (reply x) a.new.1 a.new.2 ∧
    anchored a.new.1.1 ∧ Rounds.Summed a.new.1.1 ∧
    tickets a.new.1.1 ≤ 10*wide₁ x :=
  a.posted.complete rfl
end Return

end NR15.Bay
