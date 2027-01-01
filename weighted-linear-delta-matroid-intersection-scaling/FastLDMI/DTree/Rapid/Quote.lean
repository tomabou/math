import FastLDMI.DTree.Rapid.Boot

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Arms.Dag MM Online Slots
namespace Rapid
variable {R : Type} [Fintype R] [DecidableEq R]
    {p : Online.Layout g T R} {d w : Finset I} {j : I} {l l₁ l₂ : List I}
    {g₀ : Kernels} {ε S T' C D U : ℝ} {m n k : ℕ}
    {c : Slots.Chart g T K R} {r r₁ r₂ : Replies g K}
    {post : Post g K} {fee : Fee g K} {ask : Children g K}
    {Z Z₁ Z₂ : LDMI.Mat (Slots T I R) K}

variable [DecidableEq K] {W : Window (Slots T I R) K} {s : Finset (Slots T I R)}

open Arms.Finish
variable {A : LDMI.Mat (Slots T I R) K} {z : Heads g} {ψ : R → V} {H : ℝ}

/-! # Uniform prices for a collection of dense subproblems -/

def boosted (n : ℕ) (U : ℝ) := U*((1000*(Nat.log 2 n+1):ℕ):ℝ)

structure Quote (C D ε : ℝ) (n : ℕ) (U H : ℝ) : Prop where
  density : Density C D ε n U
  cap : boosted n U ≤ H

namespace Quote
variable (sc : Quote C D ε n U H)

include sc in
theorem smaller (h : MM.Realizes g₀ ε S T' C D) (e : m ≤ n) :
    Quote C D ε m U H := by
  refine ⟨sc.density.smaller h e,le_trans ?_ sc.cap⟩
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (Nat.mul_le_mul_left 1000 (Nat.succ_le_succ (Nat.log_mono_right e))))
    (zero_le_one.trans sc.density.large)

include sc in
theorem base : U ≤ H := by
  have t : (1:ℝ) ≤ ((1000*(Nat.log 2 n+1):ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ 1000*(Nat.log 2 n+1) by omega)
  exact (le_mul_of_one_le_right (zero_le_one.trans sc.density.large) t).trans sc.cap

include sc in
theorem large : 1 ≤ H := sc.density.large.trans sc.base

include sc in
theorem inflated : Density C D ε n H :=
  ⟨sc.large,sc.density.priced.trans sc.base⟩

private theorem pay {a b t : ℕ} (v : a ≤ n) (q : b ≤ a) :
    100*(n+1)*(n+1+0*t) + (3+5*b) + tax n a b + 2000*(n+1)^2 + 40 ≤
      1000*(Nat.log 2 n+1) * (100*(n+1)*(n+1+0*t)) := by
  rw [Nat.zero_mul,Nat.add_zero]
  linarith only [tax_bound v q, q,v,Nat.zero_le n,Nat.zero_le (n^2),
    Nat.zero_le (Nat.log 2 n*(n+1)^2)]

include sc in
theorem light {x y z t : ℕ} {F : ℝ} (e : m ≤ n) (q : k ≤ m)
    (a : (x:ℝ) ≤ startFee U n 0 t)
    (b : (y:ℝ) ≤ U*(tax n m k:ℝ)+F)
    (c : (z:ℝ) ≤ U*((2000*(n+1)^2:ℕ):ℝ)) :
    ((x+(3+5*k)+y+z+40:ℕ):ℝ) ≤ startFee H n 0 t + F := by
  have o := sc.density.large
  have v := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (pay (t:=t) e q))
    (zero_le_one.trans o)
  have j : (x:ℝ)+((3+5*k:ℕ):ℝ)+(y:ℝ)+(z:ℝ)+(40:ℝ) ≤
      U*((1000*(Nat.log 2 n+1):ℕ):ℝ)*((100*(n+1)*(n+1+0*t):ℕ):ℝ) + F := by
    rw [Nat.cast_mul,← mul_assoc] at v
    have l := units o (le_refl (3+5*k))
    have r := units o (le_refl 40)
    rw [startFee] at a
    push_cast at v r l a b c ⊢
    linarith only [v,r,l,a,b,c]
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_ofNat]
  exact j.trans (add_le_add (mul_le_mul_of_nonneg_right sc.cap (Nat.cast_nonneg _)) le_rfl)

end Quote

end Rapid

end
end FastLDMI.DTree
