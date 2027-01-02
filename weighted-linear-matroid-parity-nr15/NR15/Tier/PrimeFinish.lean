import NR15.Tier.PrimePrint
import NR15.Tier.StudyScaleRun
/-! A numerical digit solver compiles to both an ordinary pass and
a record usable for signed terminal recovery. If a height bound
was not retained, one stationary reset supplies it. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Digit.Close
open NR53 NR53.Phase NR53.Branched NR53.Phys NR53.Phys.Bands NR53.Front
open NR15.Tier.Study Finset NR53.Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {σ : ℝ} {k d : ℕ}

structure Result (F : Type) [Field F] [DecidableEq F] (σ : ℝ) where
  degree : ℕ
  delay : ℕ
  tall : 1 ≤ delay
  last : Stage F → Digit.Frame F
  cert : ∀ t, Ending t (last t)
  small : ∀ t, Flag.Renew.Small (last t) (20*(t.pairs+t.rows))
  paid : Paced F Stage.input (fun t => panel (last t))
    (fun t => t.bill σ degree) (fun t => t.limit delay)

namespace Result
variable (u : Result F σ)

theorem thin (t : Stage F) : CompactEnd t (u.last t) := ⟨u.cert t,u.small t⟩

theorem finish :
    Paced F Stage.input (source u.last) (fun t => t.bill σ (u.degree+2))
      (fun t => t.limit u.delay) :=
  Paced.input.pair (u.paid.mono (fun t => rate_mono t.pos le_rfl (Nat.le_add_right ..)))

def sheets (s : 3/2 ≤ σ) : Sheets F σ where
  degree := u.degree+2
  delay := u.delay
  factor := 420
  emit t := emit t (u.last t)
  correct t := exact_sheet (u.cert t)
  rows t := (factor (u.cert t)).1
  cols t := (factor (u.cert t)).2
  paid := u.finish.thenPaid (pay_emit u.last s u.thin (Nat.le_add_left ..))

def passes (s : 3/2 ≤ σ) : Passes F σ :=
  (u.sheets s).passes (by linarith)

def record (s : 3/2 ≤ σ) (C : ℕ)
    (h : ∀ t, ∃ j q : ℕ, Restart.Short (depot (u.last t)) (j * Rounds.increment q) ∧
      j ≤ C * (t.pairs+t.rows) ∧ q ≤ C * (t.pairs+t.rows)) :
    Tier.Study.Record (u.passes s) where
  x := u.last
  completed t := (u.cert t).complete
  eq _ := rfl
  degree := u.degree
  paid := u.paid
  delay := u.tall
  small := u.small
  factor := C
  short := h

end Result
end NR15.Digit.Close
