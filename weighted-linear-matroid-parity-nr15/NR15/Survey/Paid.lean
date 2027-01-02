import NR15.Survey.Bounds
import NR15.Survey.Extract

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
open NR53.Repair.Actual.Forest
variable {a : Return δ k x} {key : Mem ℕ} {fare : ℕ}



theorem Proof.retained (h : Proof a key fare) :
    ∃ u, Extracted (wide₁ x) (slips a.b.state) a.board.2.1 u := by
  exact trimmed (stripped a.r.receipt).2

theorem Proof.billing (h : Proof a key fare) :
    uncharged (wide₁ x) a.q.out.2.1 a.board.2.1 (scale₁ x) a.q.z.hit
      (fun i => key i.val) ≤ 16 * (fare + a.q.fee) := by
  obtain ⟨_,r⟩ := h.retained
  have w := h.steps
  refine fees w a.q.register (rows_at a.r.receipt).1 (typed a.r.receipt) r h.common
    (Shoal.cover (List.Perm.refl _)) (fun _ z => z)
    (wide (t₁ x)) (gate (t₁ x) (turn₁ x)) (Shoal.extra (t₁ x).pairs (axis x) (alloc x)) ?_
  exact mul_assoc .. 


end NR15.Bay
