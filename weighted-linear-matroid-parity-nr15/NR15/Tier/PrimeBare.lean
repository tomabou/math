import NR15.Tier.PrimeCost
import NR15.Tier.StudyInvoice
import NR15.Flag.Station
/-! Initial bare surface and state supplied to the ordinary digit runner. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Digit.Prime
open NR53 NR53.Phys NR53.Skew NR53.Front NR53.Wedge NR53.Branched
open NR53.Phase NR53.Ordinary NR53.Packing Finset Matrix
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r p n h : ℕ}
  {J : Selection p} {S : Selection r} {A B : Mat F r p}
  {L : Prices r h} {c : Fin p → ℤ}

variable {σ : ℝ}

theorem paid_bare (s : 5/4 < σ) (d : ℕ) :
    Paid F (Stage.input (F:=F)) (fun t => Digit.bare (frame t)) (fun t => t.bill σ d) := by
  let hide := fun z : Digit.Bare F =>
    ((z.1.1,z.1.2.1,(((Digit.skinData z.1.2.2.1.1.1.1,z.1.2.2.1.1.1.2),z.1.2.2.1.1.2),
      fun _ : ℕ => blankPile F),z.1.2.2.2),z.2)
  have q : Fixed F hide := by unfold hide; circuit
  exact (paid s d).thenFixed q (fun t => t.budget (by linarith) d)

theorem paid_record (s : 5/4 < σ) (d : ℕ) :
    Paid F (Stage.input (F:=F)) (fun t => t.record (frame t)) (fun t => t.bill σ d) :=
  (Stage.pay_task (by linarith) d).pair (paid_bare s d)

variable (t : Stage F)

theorem ready : Opened t.array.matrix t.charge (t.read (frame t)) (frame t) := by
  rw [read]
  exact opened_frame t

theorem small : Flag.Renew.Small (frame t) (Tier.Study.span t) :=
  (fresh t).light (Tier.Study.sup t).2.2.1 ((ready t).full.reader_ready (sums t))

theorem state : Flag.Station.State t (frame t) (Tier.Study.span t) := by
  have q : Tier.Study.span t ≤ 200*Tier.Study.span t := by omega
  exact ⟨(ready t).toStored,sums t,⟨(small t).mass.trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ q) (logFactor_mono q)),
    (small t).lengths.trans (Nat.mul_le_mul_left _ (logFactor_mono q))⟩,(ready t).prepared⟩

end NR15.Digit.Prime
