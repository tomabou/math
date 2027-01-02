import NR15.Flag.Post
import NR53.WideLabUpperWaveReady

/-! The pivot part of an exposed update is priced by the number of
actually flipped coordinates, before any archiving. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Panel
open NR53 Real
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {h m k s n : ℕ} {δ : ℝ}

theorem narrow (e : 0 < δ) (p : 0 < m) (l : m ≤ h*h) (u : h+k ≤ s) (n : ℕ) :
    narrowTime (2+δ/2) m k n ≤ fee δ h s n := by
  have a : (0:ℝ) < m := Nat.cast_pos.mpr p
  have c : (m:ℝ) ≤ h*h := by exact_mod_cast l
  have d : Real.sqrt m ≤ h := Real.sqrt_le_iff.mpr ⟨by positivity,by rw [sq];exact c⟩
  have g := Real.sqrt_pos.mpr a
  have v : (m:ℝ)^(δ/2) ≤ (h:ℝ)^δ := by
    rw [show δ/2 = 1/2 * δ by ring,Real.rpow_mul a.le,← Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow g.le d e.le
  have w : (h:ℝ)+k ≤ s := by exact_mod_cast u
  have y : (1 + (k:ℝ) / Real.sqrt m) * (m:ℝ) = (Real.sqrt m + k) * Real.sqrt m := by
    have r := Real.sq_sqrt a.le
    nth_rw 2 [← r]
    field_simp
  unfold narrowTime wideTime fee
  rw [show 2+δ/2-1=1+δ/2 by ring,Real.rpow_add a,Real.rpow_one]
  calc
    _ = Real.sqrt m * (Real.sqrt m+k) * n * (m:ℝ)^(δ/2) := by
      rw [mul_comm (Real.sqrt m),← y];ring
    _ ≤ _ := by
      apply mul_le_mul _ v (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul d
        ((add_le_add_left d _).trans w) (by positivity) (by positivity)) (by positivity)

theorem paid_flip (d : 0 < δ) (x : I → Flip.Request F) (h s : I → ℕ)
    (b : ∀ i, 0 < h i) (w : ∀ i, 0 < (x i).1.1)
    (l : ∀ i, Flip.height (Flip.build (x i)) ≤ (x i).1.1)
    (m : ∀ i, Flip.height (Flip.build (x i)) ≤ h i*h i)
    (p : ∀ i, h i+(Flip.build (x i)).2.1.1 ≤ s i) :
    Paid F x (fun i => Flip.run (x i)) (fun i => fee δ (h i) (s i) (x i).1.1) := by
  have g : ∀ i, ((x i).1.1:ℝ) ≤ fee δ (h i) (s i) (x i).1.1 := by
    intro i
    have y : 0 < s i := (b i).trans_le ((Nat.le_add_right ..).trans (p i))
    refine (le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (b i)) (Nat.one_le_cast.mpr y))).trans ?_
    exact le_mul_of_one_le_right (by positivity) (one_le_rpow (Nat.one_le_cast.mpr (b i)) d.le)
  have a : Budget (fun i => fee δ (h i) (s i) (x i).1.1) :=
    fun i => (Nat.one_le_cast.mpr (w i)).trans (g i)
  have P := square_product F (δ/2) (by linarith)
  rw [show (9:ℝ)/4+δ/2 = (2+δ/2)+1/4 by ring] at P
  apply Flip.paid_thin x a l g P (thin_product F (δ/2) (by linarith)) (by linarith)
  intro i
  rcases Nat.eq_zero_or_pos (Flip.height (Flip.build (x i))) with e|e
  · rw [e,narrowTime,wideTime,Nat.cast_zero,Real.zero_rpow (by linarith : (2:ℝ)+δ/2-1 ≠ 0),zero_mul,mul_zero]
    unfold fee;positivity
  exact narrow d e (m i) (p i) _

end NR15.Flag.Panel

