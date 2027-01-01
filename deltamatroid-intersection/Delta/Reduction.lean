module

public import Delta.KernelAlgebra

/-! The zero columns and the high residual of a polynomial row system. -/
@[expose] public section

namespace Delta
open Matrix Polynomial Function Sum
noncomputable section

variable {F I J L R K : Type*} [Field F] [Fintype J] [Fintype L] [Fintype R] [Fintype K]

structure Reduction (G : Matrix I J F[X]) (A : Matrix J L F[X]) (B : Matrix J R F[X])
    (H : Matrix I R F[X]) (h : ℕ) : Prop where
  basis : Bijective (over (fromCols A B)).mulVec
  zero : G * A = 0
  residual : G * B = (X : F[X])^h • H

variable {G : Matrix I J F[X]} {A : Matrix J L F[X]} {B : Matrix J R F[X]}
    {H : Matrix I R F[X]} {h : ℕ}

namespace Reduction

theorem apply (e : Reduction G A B H h) (x : L ⊕ R → RatF F) :
    over G *ᵥ (over (fromCols A B) *ᵥ x) =
      inc F (X ^ h) • (over H *ᵥ x ∘ inr) := by
  have h₁ : over G * over A = 0 := by rw [← over_mul, e.zero, over_zero]
  have h₂ : over G * over B = inc F (X ^ h) • over H := by
    rw [← over_mul, e.residual, over_smul]
  rw [over_cols, fromCols_mulVec, mulVec_add, mulVec_mulVec, mulVec_mulVec,
    h₁, zero_mulVec, zero_add, h₂, smul_mulVec]

theorem equivalent (e : Reduction G A B H h) : Onto G ↔ Onto H := by
  have hn := inc_ne.mpr (pow_ne_zero h (X_ne_zero (R := F)))
  constructor
  · intro g y
    obtain ⟨u,hu⟩ := g (inc F (X ^ h) • y)
    obtain ⟨x,rfl⟩ := e.basis.2 u
    rw [e.apply] at hu
    exact ⟨x ∘ inr, smul_right_injective _ hn hu⟩
  · intro g y
    obtain ⟨v,hv⟩ := g ((inc F (X ^ h))⁻¹ • y)
    refine ⟨over (fromCols A B) *ᵥ Sum.elim 0 v, ?_⟩
    rw [e.apply]
    change inc F (X^h) • (over H *ᵥ v) = y
    rw [hv, smul_inv_smul₀ hn]

theorem expand {T : Matrix R K F[X]} (e : Reduction G A B H h)
    (g : BasisFor H T) : BasisFor G (fromCols A (B*T)) := by
  have aux (x : L ⊕ K → RatF F) : over (fromCols A (B*T)) *ᵥ x =
      over (fromCols A B) *ᵥ Sum.elim (x ∘ inl) (over T *ᵥ x ∘ inr) := by
    rw [over_cols, fromCols_mulVec, over_mul, ← mulVec_mulVec,
      over_cols, fromCols_mulVec_sumElim]
  refine ⟨e.equivalent.mpr g.onto, ?_, ?_, ?_⟩
  · rw [mul_fromCols, e.zero, ← Matrix.mul_assoc, e.residual, Matrix.smul_mul, g.zero, smul_zero]
    ext i (j|j) : 1 <;> rfl
  · intro x y he
    rw [aux, aux] at he
    obtain ⟨hl,hr⟩ := elim_eq.mp (e.basis.1 he)
    exact (elim_sides x).symm.trans ((elim_eq.mpr ⟨hl,g.inj hr⟩).trans (elim_sides y))
  · intro y hy
    obtain ⟨x,rfl⟩ := e.basis.2 y
    rw [e.apply, smul_eq_zero] at hy
    have hh := hy.resolve_left (inc_ne.mpr (pow_ne_zero h X_ne_zero))
    obtain ⟨v,hv⟩ := g.span _ hh
    refine ⟨Sum.elim (x ∘ inl) v, ?_⟩
    rw [aux]
    change over (fromCols A B) *ᵥ Sum.elim (x ∘ inl) (over T *ᵥ v) = _
    rw [hv,elim_sides]

end Reduction

theorem col_bijective [DecidableEq J] {P : Matrix J J F[X]} (hp : P.det ≠ 0)
    (e : L ≃ J) : Bijective (over (P.submatrix id e)).mulVec := by
  have hb := over_bijective hp
  constructor
  · intro x y h
    simp only [over_sub, submatrix_mulVec_equiv, comp_id] at h
    have hh := hb.1 h
    funext i
    simpa using congrFun hh (e i)
  · intro y
    obtain ⟨x,hx⟩ := hb.2 y
    exact ⟨x ∘ e, by rw [over_sub, submatrix_mulVec_equiv]; simpa [Function.comp_assoc]⟩

theorem split_reduction [Fintype I] [DecidableEq J] {P : Matrix J J F[X]}
    {s t : J → ℕ} (bg : Bound G 0 s) (a : Approx G s h P t) (e : L ⊕ R ≃ J)
    (lo : ∀ i, t (e (inl i)) < h) :
    let A := P.submatrix id (e ∘ inl)
    let B := P.submatrix id (e ∘ inr)
    Reduction G A B ((G*B).map (skip h)) h := by
  let A := P.submatrix id (e ∘ inl)
  let B := P.submatrix id (e ∘ inr)
  have hh (i : I) (j : R) : (G*B) i j = (G*P) i (e (inr j)) := rfl
  have hv : Vanish (G*B) h := fun i j => by rw [hh]; exact a.low _ _
  refine ⟨?_, ?_, hv.factor.symm⟩
  · have he : fromCols A B = P.submatrix id e := by ext i (j|j) : 1 <;> rfl
    change Bijective (over (fromCols A B)).mulVec
    rw [he]
    exact col_bijective a.reg _
  · ext i j : 1
    change (G*P) i (e (inl j)) = 0
    apply eq_zero_of_dvd_of_natDegree_lt (a.low _ _)
    rw [natDegree_X_pow]
    exact ((bg.mul a.bound) _ _).erase.trans_lt (lo j)

end
end Delta
