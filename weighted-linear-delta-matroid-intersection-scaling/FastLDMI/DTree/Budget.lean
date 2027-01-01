import FastLDMI.DTree.Loop

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Charging refreshes in terms of the number of actual exchanges -/

open Blocking MM MM.Schur Arms.Finish
namespace Online
variable {ε S T' C D U : ℝ} {n M r f b k : ℕ} {g₀ : Kernels}

/-- The same multiplier works on every axis up to the ambient bound.
The square root used to trigger a refresh is instead the square root
of this particular working-table dimension. -/
structure Scale (C D ε : ℝ) (n M : ℕ) (U : ℝ) : Prop where
  large : 1 ≤ U
  room : n+1 ≤ M^2
  fast : AxisPivot.rate C D ε * ((n+1:ℕ):ℝ)^ε ≤ U

namespace Scale
variable (a₀ : Scale C D ε n M U)
include a₀

theorem smaller (h : MM.Realizes g₀ ε S T' C D) (u : r ≤ n) : Scale C D ε r M U := by
  refine ⟨a₀.large,(Nat.succ_le_succ u).trans a₀.room,?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (by positivity) (by exact_mod_cast Nat.succ_le_succ u) h.positive.le)
    (AxisPivot.rate_pos h).le) a₀.fast

theorem positive : 0 < M := by
  have := a₀.room
  by_contra! u
  rw [show M = 0 from by omega] at this
  simp at this

theorem width_le (w : Width n b) : b ≤ M := by
  have l := w.lower
  have p := a₀.room
  by_contra! q
  have q' : M ≤ b-1 := by omega
  have k := Nat.pow_le_pow_left q' 2
  omega

theorem pivot (k : ℕ) :
    AxisPivot.rate C D ε * first (n+1) k ε ≤ U * (((n+1)*(n+1+M*k):ℕ):ℝ) := by
  let x : ℝ := ((n+1:ℕ):ℝ)
  have pos : 0 < x := by unfold x; positivity
  have y : x^(1/2:ℝ) ≤ M := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_iff.mpr ⟨by positivity,by unfold x; exact_mod_cast a₀.room⟩)
  have e : first (n+1) k ε = x^ε * (x*(x + x^(1/2:ℝ)*k)) := by
    change x^(2+ε) + x^(3/2+ε)*k = _
    rw [show (3/2:ℝ) = 1+1/2 by norm_num,
      Real.rpow_add pos,Real.rpow_add pos,Real.rpow_add pos,
      Real.rpow_one,Real.rpow_two]
    ring
  rw [e,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right a₀.fast (by positivity)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans a₀.large)
  rw [Nat.cast_mul,Nat.cast_add _ (M*k),Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right y (by positivity))) pos.le

theorem stack (w : Width n b) (s : f*b ≤ k) :
    (f:ℝ)*refresh C D ε n b ≤ U * ((3*(n+1)*M*k:ℕ):ℝ) := by
  have t : f*((n+1)*(n+1+M*(2*b))) ≤ 3*(n+1)*M*k := by
    have u : n+1 ≤ M*b := Nat.le_trans w.upper (by rw [sq];gcongr;exact a₀.width_le w)
    have y := Nat.mul_le_mul_left (f*(n+1)) u
    have j := Nat.mul_le_mul_left (3*(n+1)*M) s
    nlinarith
  rw [refresh]
  apply (mul_le_mul_of_nonneg_left (a₀.pivot (2*b)) (show (0:ℝ) ≤ f by positivity)).trans
  rw [mul_left_comm,← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr t) (zero_le_one.trans a₀.large)

end Scale
end Online

end
end FastLDMI.DTree
