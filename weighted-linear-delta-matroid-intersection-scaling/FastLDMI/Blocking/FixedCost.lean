import FastLDMI.Blocking.LogCost
import FastLDMI.Core.PhaseBound

/-! Numerical accounting for a complete sequence of capped augmentations.
The counters grow with successful gains and with the number of flipped axes.
All square roots and exponents in this file are proof parameters. -/

namespace FastLDMI.Blocking.Fixed
open LDMI
noncomputable section

variable {ε A B : ℝ} {m w k n g t r b L : ℕ}

/-- Cost scale for one search. -/
def base (n : ℕ) (ε : ℝ) : ℝ := (n:ℝ) ^ (2 + ε)

/-- Cost scale per pivoted pair. -/
def unit (n : ℕ) (ε : ℝ) : ℝ := (n:ℝ) ^ ((3:ℝ)/2 + ε)

/-- The total charge of a trace with square-root sum `r` and flip count `b`. -/
def charge (n r b : ℕ) (ε : ℝ) : ℝ :=
    ((r : ℝ) + 1) * base n ε + (b : ℝ) * unit n ε

theorem base_nonneg (n : ℕ) (ε : ℝ) : 0 ≤ base n ε := by
  unfold base
  positivity

theorem unit_nonneg (n : ℕ) (ε : ℝ) : 0 ≤ unit n ε := by
  unfold unit
  positivity

theorem base_ge (hn : 0 < n) (he : 0 < ε) : (n:ℝ)^2 ≤ base n ε := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold base
  rw [← Real.rpow_natCast (n:ℝ) 2]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num; linarith)

theorem charge_zero (n : ℕ) (ε : ℝ) : charge n 0 0 ε = base n ε := by
  simp [charge]

theorem charge_cons (n r b i j : ℕ) (ε : ℝ) :
    charge n (i+r) (j+b) ε =
      (i:ℝ) * base n ε + (j:ℝ) * unit n ε + charge n r b ε := by
  simp only [charge, Nat.cast_add]
  ring

theorem norm_sqrt_sq (n : ℕ) : (Nat.sqrt n : ℝ)^2 ≤ n := by
  exact_mod_cast Nat.sqrt_le' n

theorem sqrt_pos (hg : 0 < g) : 0 < Nat.sqrt g :=
  (Nat.le_sqrt).2 (by simpa using hg)

theorem sqrt_gains (hg : 0 < g) :
    Real.sqrt ((g:ℝ) + 1) ≤ 2 * Nat.sqrt g := by
  have hs := sqrt_pos hg
  have h : g < (Nat.sqrt g + 1) * (Nat.sqrt g + 1) := Nat.lt_succ_sqrt _
  have h' : g+1 ≤ (2*Nat.sqrt g)^2 :=
    calc
      _ ≤ (Nat.sqrt g+1) * (Nat.sqrt g+1) := h
      _ ≤ _ := by rw [pow_two]; gcongr <;> omega
  apply (Real.sqrt_le_left (by positivity)).2
  exact_mod_cast h'

theorem threshold_le (_hn : 0 < n) (hw : w + 1 ≤ 3*n) :
    ((Nat.sqrt w + 1 : ℕ):ℝ) ≤ 3 * Real.sqrt n := by
  have h : (Nat.sqrt w + 1)^2 ≤ 9 * n := by
    nlinarith [Nat.sqrt_le' w, Nat.sqrt_le_self w]
  have hr : ((Nat.sqrt w:ℝ)+1)^2 ≤ 9 * (n:ℝ) := by exact_mod_cast h
  push_cast
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n), Real.sqrt_nonneg (n:ℝ)]

theorem charge_le (hn : 0 < n) (ht : (t:ℝ) ≤ 3 * Real.sqrt n)
    (hr : r ≤ 4 * (L+1) * t) (hb : b ≤ 2 * (L+1) * n) :
    charge n r b ε ≤ 15 * ((L:ℝ)+1) * (n:ℝ) ^ ((5:ℝ)/2 + ε) := by
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hsr : 1 ≤ Real.sqrt n := by
    nlinarith [Real.sq_sqrt hnp.le, Real.sqrt_nonneg (n:ℝ)]
  have hL : (0:ℝ) ≤ L := Nat.cast_nonneg _
  have hr' : (r:ℝ)+1 ≤ 13 * ((L:ℝ)+1) * Real.sqrt n := by
    have hr'' : (r:ℝ) ≤ 4 * ((L:ℝ)+1) * t := by exact_mod_cast hr
    nlinarith only [hr'', mul_le_mul_of_nonneg_left ht (show 0 ≤ 4*((L:ℝ)+1) by positivity),
      mul_nonneg hL (Real.sqrt_nonneg (n:ℝ)),hsr]
  have hb' : (b:ℝ) ≤ 2 * ((L:ℝ)+1) * n := by exact_mod_cast hb
  have eq1 : Real.sqrt n * base n ε = (n:ℝ) ^ ((5:ℝ)/2+ε) := by
    unfold base
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hnp]
    congr 1
    ring
  have eq2 : (n:ℝ) * unit n ε = (n:ℝ) ^ ((5:ℝ)/2+ε) := by
    unfold unit
    conv => lhs; lhs; rw [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_add hnp]
    congr 1
    ring
  calc
    _ ≤ (13*((L:ℝ)+1)*Real.sqrt n) * base n ε +
        (2*((L:ℝ)+1)*n)*unit n ε :=
      add_le_add (mul_le_mul_of_nonneg_right hr' (base_nonneg _ _))
        (mul_le_mul_of_nonneg_right hb' (unit_nonneg _ _))
    _ = _ := by rw [mul_assoc _ (Real.sqrt _) _, mul_assoc _ (n:ℝ) _, eq1, eq2]; ring

end
end FastLDMI.Blocking.Fixed
