import FastLDMI.MM.Bank
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.FieldSimp

/-!
Rational grid for the short side of a rectangular product. The selected
index is the first one whose integral power comparison succeeds. This ties
a finite bank of fixed programs to a uniform bound for all aspect ratios.
-/

namespace FastLDMI.MM.Bank

noncomputable section

def grade (r j : ℕ) : ℝ := ((r+j : ℕ) : ℝ) / ((2*r : ℕ) : ℝ)

def roof (N k : ℕ) (ε : ℝ) : ℝ :=
  max ((N:ℝ)^(2+ε)) ((N:ℝ)^(7/4+ε) * (k:ℝ)^(1/2:ℝ))

variable {r j N k : ℕ} {ε : ℝ}

theorem grade_range (hr : 0 < r) (hj : j ≤ r) : 1/2 ≤ grade r j ∧ grade r j ≤ 1 := by
  have hp : 0 < ((2*r:ℕ):ℝ) := by positivity
  unfold grade
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  have he : (j:ℝ) ≤ r := by exact_mod_cast hj
  push_cast
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]

theorem grade_zero (hr : 0 < r) : grade r 0 = 1/2 := by
  have hp : 0 < ((2*r:ℕ):ℝ) := by positivity
  unfold grade
  rw [div_eq_iff hp.ne']
  push_cast
  ring

theorem grade_step (hr : 0 < r) (gap : 1 ≤ ((2*r:ℕ):ℝ) * ε) (hj : 0 < j) :
    grade r j ≤ grade r (j-1) + ε := by
  have hp : 0 < ((2*r:ℕ):ℝ) := by positivity
  unfold grade
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  have e : r + j = r + (j-1) + 1 := by omega
  rw [e,Nat.cast_add,Nat.cast_one]
  linarith only [gap]

theorem grade_iff (hr : 0 < r) :
    (k:ℝ) ≤ (N:ℝ)^grade r j ↔ k^(2*r) ≤ N^(r+j) := by
  have hp : 0 < ((2*r:ℕ):ℝ) := by positivity
  rw [← Real.rpow_le_rpow_iff (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _) hp,
    ← Real.rpow_mul (Nat.cast_nonneg _),grade,div_mul_cancel₀ _ hp.ne',
    Real.rpow_natCast,Real.rpow_natCast]
  norm_cast

theorem selected_grade (hr : 0 < r) (hk : k ≤ N) :
    let j := (choose r N k).value.val
    k ≤ ⌈(N:ℝ)^grade r j⌉₊ ∧ (0 < j → (N:ℝ)^grade r (j-1) < k) := by
  obtain ⟨h,prev⟩ := choose_spec r N k hk
  refine ⟨Nat.cast_le.mp (((grade_iff hr).mpr h).trans (Nat.le_ceil _)),fun hj => ?_⟩
  exact lt_of_not_ge (fun bad => (prev hj).not_ge ((grade_iff hr).mp bad))

theorem grid_exists (hε : 0 < ε) : ∃ r : ℕ, 0 < r ∧ 1 ≤ ((2*r:ℕ):ℝ) * ε := by
  obtain ⟨r,hr⟩ := exists_nat_gt (1/ε)
  have hp : 0 < r := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 1/ε) hr)
  have g := (div_lt_iff₀ hε).mp hr
  refine ⟨r,hp,?_⟩
  push_cast
  linarith only [g]

theorem roof_one (hN : 0 < N) (hε : 0 ≤ ε) : 1 ≤ roof N k ε :=
  le_trans (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N from hN)) (by linarith))
    (le_max_left _ _)

theorem grade_cost (hN : 0 < N) (hk : k ≤ N) (hε : 0 < ε) (hr : 0 < r)
    (gap : 1 ≤ ((2*r:ℕ):ℝ) * ε) {u : ℝ}
    (hu : u ≤ 7/4 + grade r (choose r N k).value.val / 2) :
    (N:ℝ)^(u+ε/2) ≤ roof N k ε := by
  let j := (choose r N k).value.val
  have hp : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hN)
  have h0 : (0:ℝ) < N := by positivity
  by_cases e : j = 0
  · change u ≤ 7/4 + grade r j / 2 at hu
    rw [e,grade_zero hr] at hu
    exact le_trans (Real.rpow_le_rpow_of_exponent_le hp (by linarith : u + ε/2 ≤ 2+ε))
      (le_max_left _ _)
  have hj : 0 < j := Nat.pos_of_ne_zero e
  have hprev : (N:ℝ)^grade r (j-1) < k := (selected_grade hr hk).2 hj
  have hs := grade_step hr gap hj
  have e' : u+ε/2 ≤ (7/4+ε) + grade r (j-1)*(1/2) := by
    change u ≤ 7/4 + grade r j / 2 at hu
    linarith only [hu,hs]
  apply le_trans (Real.rpow_le_rpow_of_exponent_le hp e')
  rw [Real.rpow_add h0,Real.rpow_mul h0.le]
  exact le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Real.rpow_nonneg h0.le _) hprev.le (by norm_num))
    (Real.rpow_nonneg h0.le _)) (le_max_right _ _)

theorem roof_second (hN : 0 < N) (k : ℕ) (ε : ℝ) :
    roof N k ε ≤ (N:ℝ)^(2+ε) + (N:ℝ)^(7/4+ε) * Real.sqrt k := by
  rw [Real.sqrt_eq_rpow,roof]
  exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))

theorem roof_first (hN : 0 < N) (k : ℕ) (ε : ℝ) :
    roof N k ε ≤ (N:ℝ)^(2+ε) + (N:ℝ)^(3/2+ε) * k := by
  have hn : 0 < (N:ℝ) := by positivity
  apply max_le (le_add_of_nonneg_right (by positivity))
  let a := (N:ℝ)^(2+ε)
  let b := (N:ℝ)^(3/2+ε) * k
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  apply le_of_sq_le_sq _ (add_nonneg ha hb)
  calc
    _ = a*b := by
      unfold a b
      rw [mul_pow,← Real.rpow_mul_natCast hn.le,← Real.rpow_mul_natCast (Nat.cast_nonneg _),
        ← mul_assoc,← Real.rpow_add hn]
      norm_num
      ring_nf
      simp
    _ ≤ (a+b)^2 := by nlinarith [mul_nonneg ha hb]

end
end FastLDMI.MM.Bank
