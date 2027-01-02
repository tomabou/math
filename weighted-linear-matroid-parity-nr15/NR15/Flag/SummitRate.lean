import NR15.Flag.SummitEcho
import NR15.Flag.SummitStudy

/-! Uniform rate for the full static task on stage dimensions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Summit
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
open NR15.Digit NR15.Tier.Study NR53.Phase
variable {F : Type} [Field F] [DecidableEq F]
  {ι : Type*} {T : ι → ℝ} {M : Fold.Panel F}
  {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
  {δ : ℝ} (pos : 0 < δ) {σ : ℝ} {t : NR15.Digit.Stage F} {x : Digit.Frame F} {a : Mem F}

open Size

theorem local_rate (x : Size) (d : ℕ) (h : 3/2 ≤ σ) :
    L x^d*A x ≤ Digit.rate σ d x.r x.p := by
  have z : D x*S x ≤ D x^σ := by
    have k : 0 < D x := zero_lt_one.trans_le x.oneD
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le x.oneD h)
    rw [show (3:ℝ)/2=1+1/2 by norm_num,Real.rpow_add k,Real.rpow_one]
    exact le_rfl
  rw [A,B,mul_assoc (_ : ℝ) (D x),mul_comm (P x),mul_comm (L x^d),Digit.rate]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right z (zero_le_one.trans x.oneP))
    (pow_nonneg (zero_le_one.trans x.oneL) d)

theorem global_rate (h : 3/2 ≤ σ) :
    ∃ C d : ℕ, ∀ (s : NR15.Digit.Stage F) (n w : ℕ),
      n ≤ Study.span s → w ≤ Study.rank s →
      work (1/4) n w s.pairs ≤ C * s.bill σ d := by
  obtain ⟨C,d,b⟩ := Size.amount
  refine ⟨C*Digit.scale σ 360 d,d,?_⟩
  intro s n w c e
  have q := Study.sup s
  let x : Size := ⟨n,w,s.pairs,Study.span s,Study.rank s,q.1,q.2.1,c,e,by
    unfold Study.span; omega⟩
  have m := Digit.rate_le d (show 0 ≤ σ by linarith) q.2.2.2.1 q.2.2.2.2
  refine (b x).2.trans ?_
  rw [mul_assoc,Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((local_rate x d h).trans m) (by positivity)

end NR15.Flag.Ordered.Bottom.Pass.Summit
