import SEDC.Translated
import SEDC.ChartCount
import WeightedEdmonds.Cube.Precision

/-!
# Presentations of the coefficient rows in the weighted search

The search observes a finite block at a partially specialized center.
Its inner matrix may be singular, even identically so on the block. In
the zero case we present the zero row. Otherwise a translation within
the block over the constant field suffices. Undoing this translation
only takes linear combinations over that field.
-/

noncomputable section
set_option autoImplicit false

namespace SEDC.Chart

open MvPolynomial WSlope WSlope.Global WSlope.Param
open scoped Classical

variable {k L : Type} [Field k] [Field L] {n m t : ℕ}

theorem shift_block (e : Block t (Fin m)) (θ : Fin m → L)
    (v : Fin t → L) (p : Poly m L) :
    WeightedCube.shift v (atBlock e θ p) =
      atBlock e (extendBlock e v + θ) p := by
  have h : (WeightedCube.shift v).comp (atBlock e θ) =
      atBlock e (extendBlock e v + θ) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      rw [RingHom.comp_apply, atBlock_X, atBlock_X, map_add, WeightedCube.shift_C]
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j,rfl⟩ := hi
        simp [WeightedCube.shift, add_assoc]
      · simp [extendBlock_zero e _ hi]
  exact DFunLike.congr_fun h p

theorem eval_block (e : Block t (Fin m)) (θ : Fin m → L)
    (v : Fin t → L) (p : Poly m L) :
    eval v (atBlock e θ p) = eval (extendBlock e v + θ) p := by
  have h : (eval v).comp (atBlock e θ) = eval (extendBlock e v + θ) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j,rfl⟩ := hi
        simp
      · simp [extendBlock_zero e _ hi]
  exact DFunLike.congr_fun h p

/-- Pull a coefficient back through a translation over the base field.
The finite support belongs to the proof of existence and is never read
by the numerical algorithm. -/
def pull (v : Fin t → k) (q : Poly t L) (i : Local t 4) :
    MvPolynomial (Param t) k :=
  ∑ a ∈ q.support, model t k a *
    C (coeff (box (Fin t) 4 i) (WeightedCube.shift (-v) (monomial a 1)))

theorem pull_degree (v : Fin t → k) (q : Poly t L) (i : Local t 4) :
    (pull v q i).totalDegree ≤ response t := by
  apply totalDegree_finsetSum_le
  intro a _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, add_zero]
  exact model_degree t k _

theorem pull_at (φ : k →+* L) (v : Fin t → k) (z : Param t → L) (i : Local t 4) :
    eval₂Hom φ z (pull v (decode z) i) =
      coeff (box (Fin t) 4 i) (WeightedCube.shift (-(φ ∘ v)) (decode z)) := by
  have hn : φ ∘ (-v) = -(φ ∘ v) := by funext j; simp
  have hs (p : Poly t L) :
      WeightedCube.shift (-(φ ∘ v)) p =
        ∑ a ∈ p.support, C (coeff a p) *
          WeightedCube.shift (-(φ ∘ v)) (monomial a 1) := by
    conv_lhs => rw [p.as_sum, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [← WeightedCube.shift_C (-(φ ∘ v)) (coeff a p), ← map_mul, C_mul_monomial, mul_one]
  rw [pull, map_sum, hs, coeff_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_mul, eval₂Hom_C, model_at, ← MvPolynomial.coeff_map, WeightedCube.map_shift,
    hn, map_monomial, map_one, coeff_C_mul]

theorem present [Infinite k] [CharP L 2] (φ : k →+* L) (e : Block t (Labels n))
    (θ : Labels n → L) (c : L) (w : Labels n → L) :
    ∃ (g : Local t 4 → MvPolynomial (Param t) k) (z : Param t → L),
      (∀ i, (g i).totalDegree ≤ response t) ∧ ∀ i,
        eval₂Hom φ z (g i) = coeff (box (Fin t) 4 i) (atBlock e θ (scaled c w)) := by
  by_cases h : atBlock e θ (scaled c w) = 0
  · exact ⟨0,0,by simp,by simp [h]⟩
  obtain ⟨v,hv⟩ := Weighted.Capacity.nonvanish φ _ h
  rw [eval_block] at hv
  obtain ⟨z,hz⟩ := represent_at e c w _ hv
  rw [← shift_block] at hz
  refine ⟨pull v (decode z), z, pull_degree _ _, ?_⟩
  intro i
  rw [pull_at, ← hz, WeightedCube.shift_add, neg_add_cancel, WeightedCube.shift_zero]

open WeightedCube.Table WeightedCube.Carrier WeightedCube.Vars

theorem rows [Infinite k] [CharP k 2] (S R : Finset (Labels n)) (b : Labels n → k)
    (c : k) (w : Labels n → k) :
    Nonempty (Presentation (pureRows S R 4 b (scaled c w))
      (response S.card) (Weighted.Capacity.orbit 4 S.card)) := by
  rw [pureRows_eq]
  let φ := WeightedCube.Vars.const (Labels n ⊕ Rows S 4) (K := k)
  let θ := Weighted.Capacity.chartMap S 4 ∘ point (active R) b
  letI : CharP (RF (Labels n ⊕ Rows S 4) k) 2 :=
    charP_of_injective_ringHom φ.injective 2
  obtain ⟨g,z,hg,hz⟩ := present φ (Weighted.Capacity.embed S) θ (φ c) (φ ∘ w)
  refine ⟨{ Ξ := Param S.card, g := g ∘ Weighted.Capacity.reorder S, a := z,
            degree := fun i => hg _, count := count S.card, value := ?_ }⟩
  intro i
  simp only [Function.comp_apply]
  rw [Weighted.Capacity.rows_at, scaled_map]
  exact hz _

end SEDC.Chart

end
