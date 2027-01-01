import FastLDMI.DTree.Rapid.Engine
import FastLDMI.Tier.Panel.Solver

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open MM Tier Tier.Service Tier.Traverse Scaling Arms.Dag
namespace Admission

variable {g₀ : MM.Kernels} {ε S T' C D : ℝ} {n m N M u γ : ℕ} {policy : Policy}

/-! # One coefficient for the two deterministic processors and the probe -/

def reserve (C D ε : ℝ) (N : ℕ) :=
  1 + TimeSplit.factor (Blocking.AxisPivot.rate C D ε) ε N

def price (C D ε : ℝ) (N : ℕ) :=
  400000000000000 * reserve C D ε N * (bits N)^2 + Service.rate C D ε N

theorem service : Service.rate C D ε N ≤ price C D ε N := Nat.le_add_left ..

theorem large : 1 ≤ reserve C D ε N := Nat.le_add_right ..

theorem trial : 400000000000000 ≤ price C D ε N := by
  have x : 0 < reserve C D ε N := large
  have y : 0 < bits N := bits_pos _
  exact ((Nat.le_mul_of_pos_right _ x).trans (Nat.le_mul_of_pos_right _ (pow_pos y 2))).trans
    (Nat.le_add_right ..)

theorem small (q : Size m N M u) :
    6*(m+1)+1 ≤ N ∧ M ≤ N ∧ m+1 ≤ N := by
  have t := q.large
  have a := q.pos
  have h := q.height
  refine ⟨by omega,?_,by omega⟩
  by_contra! e
  have v : 4*N < N^2 := by nlinarith
  have w := Nat.pow_le_pow_left e.le 2
  omega

theorem promoted (real : MM.Realizes g₀ ε S T' C D) (s : Size m N M u) :
    Online.Scale C D ε (6*(m+1)) M (reserve C D ε N) := by
  have v := (small s).1
  have t : Blocking.AxisPivot.rate C D ε * (N:ℝ)^ε ≤ reserve C D ε N :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left ..))
  refine ⟨by exact_mod_cast (large (C:=C) (D:=D) (ε:=ε) (N:=N)),
    v.trans s.cover,le_trans ?_ t⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr v) real.positive.le)
    (Blocking.AxisPivot.rate_pos real).le

theorem expanded (real : MM.Realizes g₀ ε S T' C D) (s : Size m N M u) :
    Rapid.Density C D ε (6*(m+1)) (↑(reserve C D ε N * u)) := by
  have p := promoted real s
  have r : ((6*(m+1)+1:ℕ):ℝ)^(1/4:ℝ) ≤ u := by
    simpa using TimeSplit.fraction (show 0 < 4 from by decide) ((small s).1.trans s.fourth)
  rw [Nat.cast_mul]
  refine ⟨one_le_mul_of_one_le_of_one_le p.large (by exact_mod_cast s.up),?_⟩
  rw [add_comm (1/4:ℝ) ε,Real.rpow_add (by positivity),← mul_assoc]
  exact mul_le_mul p.fast r (by positivity) (Nat.cast_nonneg _)

end Admission

end
end FastLDMI.DTree
