import FastLDMI.Star.Testing

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Even
open Star
noncomputable section

variable {I V K : Type} [Fintype I] [DecidableEq I] [Field K]
    [Fintype V] [DecidableEq V] {A : Mat I K} {S T U : Finset I}
    {x y h i : I} {d t u : Finset V} {p j : V} {l m n : ℕ}

open Pf

def factor (K : Type) [Field K] (S T : Finset I) (x : I) :=
  sign K S x / sign K (insert x T) x

theorem factor_ne (K : Type) [Field K] (S T : Finset I) (x : I) :
    factor K S T x ≠ 0 := div_ne_zero (sign_ne_zero _ _) (sign_ne_zero _ _)

theorem factor_map {F : Type} [Field F] (f : K →+* F) (S T : Finset I) (x : I) :
    f (factor K S T x) = factor F S T x := by rw [factor,factor,map_div₀,sign_map,sign_map]

theorem contraction (a : Alt A) (S T : Finset I) :
    cof A S ⬝ᵥ A *ᵥ cof A T =
      ∑ i ∈ S \ T, factor K S T i * pf A (S.erase i) * pf A (insert i T) := by
  change ∑ i, cof A S i * mv A (cof A T) i = _
  rw [←sum_subset (subset_univ (S \ T)) (f:=fun i => cof A S i * mv A (cof A T) i) ?_]
  · refine sum_congr rfl fun i h => ?_
    obtain ⟨g,u⟩ := mem_sdiff.mp h
    have x := mv_erase a (mem_insert_self i T)
    rw [erase_insert u] at x
    rw [cof,del,if_pos g,←x,factor]
    have := sign_ne_zero (K:=K) (insert i T) i
    field_simp
  intro i _ y
  dsimp only
  by_cases e : i ∈ S
  · rw [(cof_null a T).2 _ (by simpa [e] using y),mul_zero]
  rw [cof_supp _ _ _ e,zero_mul]

end
end FastLDMI.Even
