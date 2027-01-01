import FastLDMI.Tier.Maximum.Exchange

/-! # Budget of an uncapped duplicated-table search -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Maximum
open Polar Polar.Bundle Arbor DTree DTree.Root DTree.Online MM Arms.Dag
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {E : Matrix T T K} {F : Matrix T V K} {B : Matrix V V K}

variable {n N d M γ k m ℓ H₀ W : ℕ} {u : DTree.Registry g}
    {ε S T' C D R : ℝ} {g₀ : Kernels}



open Blocking Scaling
def rate (T' C D ε : ℝ) (N : ℕ) :=
  TimeSplit.factor (Fixed.rate T' C D ε) ε N * (bits N+1)

theorem width (q : Service.Size (Fintype.card (Axes T I)) N M d) :
    3*Fixed.width T (Axes T I) ≤ N := by
  have a := q.large
  have b := q.pos
  rw [Fixed.width_eq]
  simp only [Axes,Fintype.card_sum] at a b ⊢
  omega

theorem paid (real : MM.Realizes g₀ ε S T' C D)
    (n : 3*m ≤ N) (s : 0 < m) (p : N ≤ M^2) (w : rate T' C D ε N ≤ γ) :
    Fixed.rate T' C D ε * (15 * ((Fixed.levels m:ℝ)+1) * (m:ℝ)^((5:ℝ)/2+ε)) ≤
      ((15*γ*N^2*M:ℕ):ℝ) := by
  have h : (0:ℝ) < m := by exact_mod_cast s
  have e : (m:ℝ)^((5:ℝ)/2+ε) = (m:ℝ)^ε * (m:ℝ)^2 * Real.sqrt m := by
    rw [Real.sqrt_eq_rpow,show (m:ℝ)^2 = (m:ℝ)^(2:ℝ) by simp,← Real.rpow_add h,← Real.rpow_add h]
    congr 1; ring
  have g : Real.sqrt (m:ℝ) ≤ M := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by exact_mod_cast (show m ≤ M^2 by omega)⟩
  have u : Fixed.rate T' C D ε * (m:ℝ)^ε ≤
      TimeSplit.factor (Fixed.rate T' C D ε) ε N :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (show (m:ℝ) ≤ N by exact_mod_cast (show m ≤ N by omega))
        real.positive.le) (Fixed.rate_pos real).le).trans (Nat.le_ceil _)
  have r : Fixed.levels m ≤ bits N :=
    Nat.succ_le_succ (Quota.log_mono n)
  have t : (Fixed.rate T' C D ε * (m:ℝ)^ε) * ((Fixed.levels m:ℝ)+1) ≤ γ := by
    have v := Nat.cast_le (α:=ℝ) |>.mpr w
    unfold rate at v
    push_cast at v
    exact le_trans (mul_le_mul u (by exact_mod_cast Nat.add_le_add_right r 1)
      (by positivity) (by positivity)) v
  rw [e]
  push_cast
  calc
    _ = 15*((Fixed.rate T' C D ε * (m:ℝ)^ε) * ((Fixed.levels m:ℝ)+1)) *
        (m:ℝ)^2 * Real.sqrt m := by ring
    _ ≤ _ := by
      have : (m:ℝ) ≤ N := by exact_mod_cast (show m ≤ N by omega)
      gcongr

end
end FastLDMI.Tier.Maximum
