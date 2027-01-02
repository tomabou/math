import NR15.Press.Serial

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Press

open NR53 NR53.Branched NR53.Branched.Restart NR53.Phys NR53.Phys.Uncut NR53.Ordinary
open NR53.Substitute.Pool NR15.Flag NR15.Flag.Renew Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D w : ℕ}
  {T : ι → Digit.Stage F} {X : ι → Digit.Frame F} {U : ι → Ordinary.Answer}
  {H P R Q : ι → ℕ} {B : ι → ℝ}

theorem pay_rank (p : 0 < δ)
    (g : ∀ i, Ready δ (T i) (X i) (U i) (H i) (Q i) (P i) (R i)) :
    Paid F (fun i => input (T i) (X i) (U i))
      (fun i => (Renew.order (T i) (X i) (U i)).2)
      (fun i => bill δ (H i) (Q i) (P i)) := by
  choose D u using fun i => (g i).grant
  exact (pay_page g).seq (serial p u)

theorem pay_start (p : 0 < δ)
    (g : ∀ i, Ready δ (T i) (X i) (U i) (H i) (Q i) (P i) (R i)) :
    Paced F (fun i => input (T i) (X i) (U i))
      (fun i => (Digit.bare (turn (T i) (X i) (U i)),(Renew.order (T i) (X i) (U i)).2))
      (fun i => bill δ (H i) (Q i) (P i)) (fun i => logFactor (P i)) :=
  (pay_bare p g).pair ((pay_rank p g).paced _)


end NR15.Press
