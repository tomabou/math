import FastLDMI.TimeSplit.Tile

/-!
# Two simultaneous estimates for each multiplication panel

The factor depending on the outer size n is shared by all recursive
intervals. The tile scale itself may be much smaller.
-/

namespace FastLDMI.TimeSplit

open MM MM.Schur Matrix
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n p m b : ℕ} {d : Bank}

variable {ε C : ℝ} {M u : ℕ}

def factor (C ε : ℝ) (n : ℕ) := ⌈C*(n:ℝ)^ε⌉₊

theorem fraction {a x : ℕ} (ha : 0 < a) (h : b ≤ x^a) :
    (b:ℝ) ^ (1/(a:ℝ)) ≤ (x:ℝ) := by
  have h' := Real.rpow_le_rpow (Nat.cast_nonneg (α:=ℝ) b)
    (Nat.cast_le.mpr h) (by positivity : (0:ℝ) ≤ 1 / a)
  rw [Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg _),
    mul_one_div_cancel (by positivity),Real.rpow_one] at h'
  exact h'

theorem roof_thin (pos : 0 < b) (cover : b ≤ M^2) (m : ℕ) (ε : ℝ) :
    Bank.roof b m ε ≤ (b:ℝ)^ε * b * ((b:ℝ) + M*m) := by
  have sq : (b:ℝ)^(1/2:ℝ) ≤ M := by simpa using fraction (by decide) cover
  have hb : 0 < (b:ℝ) := by positivity
  refine (Bank.roof_first pos m ε).trans ?_
  rw [show (2:ℝ)+ε = ε+1+1 by ring,show (3:ℝ)/2+ε = ε+1+1/2 by ring,
    Real.rpow_add hb,Real.rpow_add hb,Real.rpow_add hb,Real.rpow_one,mul_add,← mul_assoc]
  gcongr
  rw [Real.rpow_add hb,Real.rpow_one]

theorem roof_wide (pos : 0 < b) (cover : b ≤ u^4) (small : m ≤ b) (ε : ℝ) :
    Bank.roof b m ε ≤ (b:ℝ)^ε * b * ((b:ℝ)*u) := by
  have qt : (b:ℝ)^(1/4:ℝ) ≤ u := by simpa using fraction (by decide) cover
  have hb : 0 < (b:ℝ) := by positivity
  have one : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b from pos)
  have up : 1 ≤ (u:ℝ) := (Real.one_le_rpow one (by norm_num : (0:ℝ) ≤ 1/4)).trans qt
  unfold Bank.roof
  apply max_le
  · rw [show (2:ℝ)+ε = ε+1+1 by ring,Real.rpow_add hb,Real.rpow_add hb,Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hb.le up) (by positivity)
  · calc
      _ ≤ (b:ℝ)^(7/4+ε) * (b:ℝ)^(1/2:ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr small) (by norm_num)) (by positivity)
      _ = (b:ℝ)^ε * b * ((b:ℝ)*(b:ℝ)^(1/4:ℝ)) := by
        rw [← Real.rpow_add hb,show (7:ℝ)/4+ε+1/2 = ε+1+(1+1/4) by ring,
          Real.rpow_add hb,Real.rpow_add hb,Real.rpow_add hb,Real.rpow_one]
      _ ≤ _ := by gcongr

theorem tile_cost (g : Bank.Performance d ε C) (e : 0 ≤ ε)
    (pos : 0 < b) (size : b ≤ n) (hm : m ≤ b) (hp : p ≤ b) (K : Type) [Field K]
    {z : ℕ} (bound : Bank.roof b m ε ≤ (b:ℝ)^ε * b * z) :
    d.time K b b p m ≤ factor C ε n * b * z := by
  have h : C * (b:ℝ)^ε ≤ (factor C ε n:ℝ) := by
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr size) e) g.pos.le).trans (Nat.le_ceil _)
  apply (Nat.cast_le (α:=ℝ)).mp
  push_cast
  calc
    _ ≤ C * Bank.roof b m ε := g.bound K pos le_rfl hp hm
    _ ≤ C * ((b:ℝ)^ε * b * z) := mul_le_mul_of_nonneg_left bound g.pos.le
    _ = C * (b:ℝ)^ε * b * z := by ring
    _ ≤ _ := by gcongr

end
end FastLDMI.TimeSplit
