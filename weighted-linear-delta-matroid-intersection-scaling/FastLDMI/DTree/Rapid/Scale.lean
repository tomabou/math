import FastLDMI.DTree.Rapid.Clip

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {i : V}

open Arms.Dag MM Online Slots
namespace Rapid
variable {R : Type} [Fintype R] [DecidableEq R]
    {p : Online.Layout g T R} {d w : Finset I} {j : I} {l l₁ l₂ : List I}
    {g₀ : Kernels} {ε S T' C D U : ℝ} {m n k : ℕ}
    {c : Slots.Chart g T K R} {r r₁ r₂ : Replies g K}
    {post : Post g K} {fee : Fee g K} {ask : Children g K}
    {Z Z₁ Z₂ : LDMI.Mat (Slots T I R) K}

/-! # B14's second alternative at a uniform density scale -/

open Blocking.AxisPivot

structure Density (C D ε : ℝ) (n : ℕ) (U : ℝ) : Prop where
  large : 1 ≤ U
  priced : rate C D ε * ((n+1:ℕ):ℝ)^(1/4+ε) ≤ U

variable (h : MM.Realizes g₀ ε S T' C D)
include h in
theorem Density.smaller (sc : Density C D ε n U) (e : m ≤ n) :
    Density C D ε m U := by
  have p := h.positive
  exact ⟨sc.large, (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg (m+1)) (Nat.cast_le.mpr (Nat.succ_le_succ e))
      (by linarith : 0 ≤ 1/4+ε)) (rate_pos h).le).trans sc.priced⟩

theorem units (a : 1 ≤ U) {i j : ℕ} (e : i ≤ j) :
    (i:ℝ) ≤ U*(j:ℝ) :=
  (Nat.cast_le.mpr e).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) a)

theorem second_le (s : k ≤ n) :
    Schur.second (n+1) k ε ≤ ((n+1:ℕ):ℝ)^(1/4+ε)*(2*((n+1:ℕ):ℝ)^2) := by
  let x : ℝ := ((n+1:ℕ):ℝ)
  have a : 1 ≤ x := by unfold x; exact_mod_cast (show 1 ≤ n+1 from Nat.succ_pos n)
  have b : 0 < x := by linarith
  have r : (k:ℝ) ≤ x := Nat.cast_le.mpr (s.trans (Nat.le_succ _))
  have t : x^(2+ε) ≤ x^(9/4+ε) := Real.rpow_le_rpow_of_exponent_le a (by linarith)
  have p : x^(7/4+ε)*Real.sqrt k ≤ x^(9/4+ε) := by
    have q := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt r)
      (show 0 ≤ x^(7/4+ε) from by positivity)
    rw [Real.sqrt_eq_rpow x,← Real.rpow_add b,show 7/4+ε+1/2 = 9/4+ε by ring] at q
    exact q
  have z : x^(9/4+ε) = x^(1/4+ε)*x^2 := by
    rw [show 9/4+ε = 1/4+ε+(↑(2:ℕ):ℝ) by norm_num;ring,Real.rpow_add b,Real.rpow_natCast]
  change x^(2+ε)+x^(7/4+ε)*Real.sqrt k ≤ x^(1/4+ε)*(2*x^2)
  linarith only [t,p,z]

include h in
theorem Density.pivot [DecidableEq K] (sc : Density C D ε n U) (v : Index V)
    (e : v.len ≤ n) (A : LDMI.Mat V K) (t : Finset V) :
    let y := Index.run g₀ v A t
    ResultOK A t y.value ∧ (y.cost:ℝ) ≤ U*((2*(v.len+1)^2:ℕ):ℝ) := by
  obtain ⟨a,b⟩ := Index.run_spec h v A t
  have c : t.card ≤ v.len := v.length.symm ▸ card_le_univ _
  refine ⟨a,b.trans ?_⟩
  apply (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (second_le c))
    (rate_pos h).le).trans
  rw [← mul_assoc, Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right (sc.smaller h e).priced (by positivity)

end Rapid

end
end FastLDMI.DTree
