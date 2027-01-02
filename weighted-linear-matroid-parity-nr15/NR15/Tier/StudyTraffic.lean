import NR15.Tier.StudySignalCost
import NR15.Digit.Finish

/-! Signed adjustment and reset replay fit the ordinary digit bill. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR15.Digit
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ} {I : Type*}
  {t : I → Stage F} {x : I → Digit.Frame F} {a : I → Mem F}

def fee (σ : ℝ) (t : Stage F) := 2673*unit σ t

theorem covers (h : 3/2 ≤ σ) (t : Stage F) : (span t:ℝ) ≤ fee σ t := by
  have k : 1 ≤ (rank t:ℝ)^σ :=
    Real.one_le_rpow (by exact_mod_cast (sup t).1) (by linarith)
  have l : 1 ≤ (logFactor (span t+rank t):ℝ)^2 :=
    one_le_pow₀ (by exact_mod_cast logFactor_pos _)
  have e : (span t:ℝ) ≤ unit σ t :=
    (le_mul_of_one_le_left (by positivity) k).trans (le_mul_of_one_le_right (by positivity) l)
  exact e.trans (le_mul_of_one_le_left (by exact le_trans (by positivity) e) (by norm_num))

theorem room (h : 3/2 ≤ σ) (t : Stage F) : 1 ≤ fee σ t :=
  le_trans (by exact_mod_cast (sup t).2.2.1) (covers h t)

theorem allowance (h : 3/2 ≤ σ) (t : Stage F) {k : ℕ} (m : 2 ≤ k) :
    fee σ t ≤ ↑(2673*Digit.scale σ 360 2:ℕ)*t.bill σ k := by
  have v := (sup t).2.2.2
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((rate_le 2 (show 0 ≤ σ by linarith) v.1 v.2).trans
      (mul_le_mul_of_nonneg_left (rate_mono t.pos le_rfl m) (by positivity))) (by norm_num)

theorem pay_column (h : 3/2 ≤ σ) (t : I → Stage F) (x : I → Digit.Frame F)
    (a : I → Mem F) (p : ∀ i, Thin (t i) (x i)) {k : ℕ} (m : 2 ≤ k) :
    Paid F (fun i => ((t i).input,panel (x i),a i))
      (fun i => next (params (t i) (x i) (a i))) (fun i => (t i).bill σ k) := by
  let T := fun i => fee σ (t i)
  have b : Budget T := fun i => room h (t i)
  have e : ∀ i, Issued (request (params (t i) (x i) (a i))) := by
    intro i
    obtain ⟨q⟩ := (p i).cert.witness
    exact q.paid (a i)
  have v : ∀ i, (↑(2*(t i).pairs:ℕ):ℝ) ≤ T i :=
    fun i => le_trans (by unfold span;norm_cast;omega) (covers h _)
  have w : ∀ i, (↑(2*(t i).x.pairs:ℕ):ℝ) ≤ T i :=
    fun i => le_trans (by unfold Stage.pairs;norm_cast;omega) (v i)
  exact ((paid_params b).seq
    (paid_next (fun i => params (t i) (x i) (a i)) b w v e
      (fun i => (p i).invoice_bound h _ _))).grow _ (fun i => allowance h _ m)

end NR15.Tier.Study
