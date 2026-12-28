import GMP.Graphic.Level

/-!
# Shortening both sides of a residual entry

A replacement that is valid on a subspace of right sides need not remain
valid when one changes another probe. This file proves that the two
changes may be made together in distinct maximal shells. We use the
inverse support bound twice, including once with a coordinate vector
as the entire right side. This avoids choosing a basis of an annihilator.
-/

namespace GMP.Graphic

open Matrix Finset

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Local data of a difference of probe columns. The external requirements
only constrain edges that meet a tested row in the shell. -/
structure LocalChange (N : Mat I I) (lev : I → ℤ) (guard : I → Prop)
    (H : Finset I) (f g : ℤ) (δ : Vec I) : Prop where
  outside : ∀ i, i ∉ H → δ i ≠ 0 → g < lev i ∧ ¬guard i
  contact : ∀ i ∈ H, lev i < f ∨ guard i →
    ∀ j, j ∉ H → N i j ≠ 0 → g < lev j ∧ ¬guard j
  vanishes : ∀ v : Vec I, (∀ j, j ∉ H → v j = 0) →
    (∀ i ∈ H, lev i < f ∨ guard i → (N *ᵥ v) i = 0) → δ ⬝ᵥ v = 0

namespace LocalChange

variable {N : Mat I I} {lev : I → ℤ} {guard : I → Prop}
    {H K : Finset I} {f g : ℤ} {δ ε u v : Vec I}

theorem zero (h : LocalChange N lev guard H f g δ)
    (rhs : ∀ i ∈ H, lev i < f ∨ guard i → (N *ᵥ v) i = 0)
    (far : ∀ j, j ∉ H → g < lev j → ¬guard j → v j = 0) : δ ⬝ᵥ v = 0 := by
  let v₀ := fun i => if i ∈ H then v i else 0
  have hh (i : I) (hi : i ∈ H) (small : lev i < f ∨ guard i) : (N *ᵥ v₀) i = 0 := by
    rw [← rhs i hi small]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ H
    · simp [v₀, hj]
    by_cases e : N i j = 0
    · simp [e]
    obtain ⟨gt, ga⟩ := h.contact i hi small j hj e
    simp [v₀, hj, far j hj gt ga]
  rw [← h.vanishes v₀ (fun i hi => by simp [v₀, hi]) hh]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ H
  · simp [v₀, hj]
  by_cases e : δ j = 0
  · simp [e]
  obtain ⟨gt, ga⟩ := h.outside j hj e
  simp [v₀, hj, far j hj gt ga]

theorem one_side (h : LocalChange N lev guard H f g δ)
    (reg : N.det ≠ 0) (bound : Ceiling N lev (f+g))
    (hi : Above lev f u) (good : ∀ i ∈ H, guard i → u i = 0) :
    δ ⬝ᵥ N⁻¹ *ᵥ u = 0 := by
  apply h.zero
  · rw [mulVec_mulVec, N.mul_nonsing_inv (isUnit_iff_ne_zero.mpr reg), one_mulVec]
    intro i ii hg
    rcases hg with h₁|h₁
    · by_contra ne
      exact h₁.not_ge (hi i ne)
    · exact good i ii h₁
  · intro j _ hj _
    exact bound.kill u f hi j (by omega)

theorem symm_inv (sym : Nᵀ = N) (a b : Vec I) :
    a ⬝ᵥ N⁻¹ *ᵥ b = b ⬝ᵥ N⁻¹ *ᵥ a := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_nonsing_inv, sym, dotProduct_comm]

/-- The inverse image of a local change is zero at every unprotected
position above the level of the opposite probe. -/
theorem high (h : LocalChange N lev guard H f g δ)
    (reg : N.det ≠ 0) (sym : Nᵀ = N) (bound : Ceiling N lev (f+g))
    (j : I) (hj : f ≤ lev j) (gj : ¬guard j) :
    (N⁻¹ *ᵥ δ) j = 0 := by
  have ht : Above lev f (Pi.single j 1) := by
    intro i hi
    by_cases e : i = j
    · exact e.symm ▸ hj
    · simp [e] at hi
  have hg (i : I) (_ : i ∈ H) (gi : guard i) : (Pi.single j 1 : Vec I) i = 0 := by
    have e : i ≠ j := fun h => gj (h ▸ gi)
    simp [e]
  have hz := h.one_side reg bound ht hg
  rw [symm_inv sym, single_dotProduct, one_mul] at hz
  exact hz

/-- Vanishing of the mixed term uses disjointness of the two maximal shells. -/
theorem mixed (h : LocalChange N lev guard H f g δ)
    (k : LocalChange N lev guard K g f ε)
    (d : Disjoint H K)
    (reg : N.det ≠ 0) (sym : Nᵀ = N) (bound : Ceiling N lev (f+g)) :
    δ ⬝ᵥ N⁻¹ *ᵥ ε = 0 := by
  apply h.zero
  · rw [mulVec_mulVec, N.mul_nonsing_inv (isUnit_iff_ne_zero.mpr reg), one_mulVec]
    intro i hi test
    by_contra bad
    obtain ⟨le, hg⟩ := k.outside i (Finset.disjoint_left.mp d hi) bad
    exact test.elim (fun x => x.not_ge le.le) hg
  · intro j _ hj gj
    exact k.high reg sym (by rwa [add_comm]) j hj.le gj

theorem simultaneous (h : LocalChange N lev guard H f g δ)
    (k : LocalChange N lev guard K g f ε)
    (d : Disjoint H K)
    (reg : N.det ≠ 0) (sym : Nᵀ = N) (bound : Ceiling N lev (f+g))
    (hu : Above lev g u) (gu : ∀ i ∈ K, guard i → u i = 0)
    (hv : Above lev f v) (gv : ∀ i ∈ H, guard i → v i = 0) :
    (u+δ) ⬝ᵥ N⁻¹ *ᵥ (v+ε) = u ⬝ᵥ N⁻¹ *ᵥ v := by
  have hy := k.one_side reg (by rwa [add_comm]) hu gu
  rw [symm_inv sym] at hy
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h.mixed k d reg sym bound,
      hy, h.one_side reg bound hv gv, add_zero, add_zero, add_zero]

end LocalChange
end GMP.Graphic
