import NR15.Flag.ScriptCompact

/-! The aggregate replay bound is linear in the number of probes
plus the number of stages, including the row setup cost. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Script
open NR53 NR15.Run NR15.Root.Flag Numerical Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w r : ℕ}
    {δ : ℝ} {ι : Type*} {T : ι → ℝ}
    {G H : Mem F}
variable {X : Trial F} {A : Track F} {v : Static.Answers F}

def fee (δ : ℝ) (r k : ℕ) :=
  ((logFactor r:ℝ)+1) * ((logFactor r:ℝ)+1) * ((r:ℝ)+1) * Loom.factor δ k
def bill (δ : ℝ) (r k d m : ℕ) := 60 * fee δ r k * ((m:ℝ)+d+1)

theorem amount (d : 0 < δ) : 1 ≤ fee δ r k :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by simp) (by simp)) (by simp)) (Loom.factor_one d k)

theorem billed (d : 0 < δ) : (m:ℝ) + i + 1 ≤ bill δ r k i m := by
  exact le_mul_of_one_le_left (by positivity)
    (show (1:ℝ) ≤ 60*fee δ r k by linarith [amount (r:=r) (k:=k) d])

theorem grouped (X : Trial F) :
    (∑ q ∈ range X.1.1, Static.small (plan X) q) = X.2.1.1 * work X.1 + X.1.1 := by
  rw [work,mul_sum]
  have s : (X.1.1:ℝ) = ∑ _q ∈ range X.1.1, (1:ℝ) := by simp
  rw [s,← sum_add_distrib]
  apply sum_congr rfl
  intro t h
  change X.2.1.1 * Query.charge (actions X.1 t) + 1 = _
  rw [act (mem_range.mp h)]

theorem coarse {d b p L f : ℝ} (D : 0 ≤ d) (B : 0 ≤ b) (P : 0 ≤ p)
    (l : 1 ≤ L) (g : 1 ≤ f) :
    p*b + d + (1 + L * (d + (3*(b+1)*d + (2*b+2*b+b) * (L*(9*(p+d+1)*f))))) ≤
      60 * (L * L * (b+1)*f) * (p+d+1) := by
  have x : 1 ≤ L*L*f := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le l l) g
  have y : L ≤ L*L*f :=
    (le_mul_of_one_le_right (by linarith) l).trans
      (le_mul_of_one_le_right (by positivity) g)
  have e : p*b+d+1 ≤ 2*(b+1)*(p+d+1) := by nlinarith
  have z : d+3*(b+1)*d ≤ 4*(b+1)*(p+d+1) := by nlinarith
  have r := e.trans (le_mul_of_one_le_left (by positivity) x)
  have t := mul_le_mul y z (by positivity) (by positivity)
  have q := mul_nonneg (show 0 ≤ L*L*f by positivity) (show 0 ≤ (b+1)*(p+d+1) by positivity)
  have s := mul_nonneg (show 0 ≤ L*L*f by positivity) (show 0 ≤ p+d+1 by positivity)
  linear_combination r + t + 9*q + 45*s

end NR15.Flag.Script
