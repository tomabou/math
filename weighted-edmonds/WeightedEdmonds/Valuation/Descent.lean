import WeightedEdmonds.Valuation.Mesh

/-!
# Descending the Hasse rows to the degree-zero field

The descent uses the full Hasse coefficient identity. No separability
assumption is needed. The common zero fiber and the observations
at every point are unchanged under this operation.
-/

noncomputable section
namespace Weighted.Hasse

open MvPolynomial Set

variable {I J k E E' Ω : Type} [Field k] [Field E] [Field E'] [Algebra k E]
    [Algebra k E'] [Field Ω]

theorem expand_map (φ : E →+* E') (p : MvPolynomial I E) :
    expand (map φ p) = map (map φ) (expand p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [expand]
  | add _ _ h g => rw [map_add,map_add,h,g,map_add,map_add]
  | mul_X _ i h => rw [map_mul,map_mul,h,map_mul,map_mul]; simp [expand]

theorem homogeneous_pull (φ : E →+* E') (p : MvPolynomial I E) {j : ℕ}
    (h : (map φ p).IsHomogeneous j) : p.IsHomogeneous j := by
  intro d hd
  apply h
  rw [coeff_map]
  exact (map_ne_zero_iff _ φ.injective).mpr hd

variable [Fintype J] {p : J → MvPolynomial I E}

theorem rows_pull (φ : E →ₐ[k] E') {g : J → MvPolynomial I E'}
    (hg : Rows k g) (he : ∀ i, map φ.toRingHom (p i) = g i) : Rows k p where
  graded := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := hg.graded _ (mem_range_self i)
    exact ⟨j,homogeneous_pull φ.toRingHom _ (by rw [he]; exact hj)⟩
  deriv := by
    intro i a
    obtain ⟨c,hc⟩ := hg.deriv i a
    refine ⟨c,?_⟩
    apply map_injective (σ := I) φ.toRingHom φ.injective
    rw [← coeff_map,← expand_map,he,hc,map_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_mul,map_C,he]
    exact congrArg (fun x ↦ C x * g l) (φ.commutes (c l)).symm

namespace Rows

theorem exists_pull (h : Rows k p) (i : J) :
    ∃ f : MvPolynomial I (ground k p), map (ground k p).val.toRingHom f = p i := by
  change p i ∈ Set.range ⇑(map (σ := I) (ground k p).val.toRingHom)
  rw [mem_range_map_iff_coeffs_subset]
  intro c hc
  obtain ⟨d,_,rfl⟩ := mem_coeffs_iff.mp hc
  exact ⟨⟨_,h.coeff_mem i d⟩,rfl⟩

def pull (h : Rows k p) (i : J) : MvPolynomial I (ground k p) := (h.exists_pull i).choose

theorem extend (h : Rows k p) (i : J) :
    map (ground k p).val.toRingHom (h.pull i) = p i := (h.exists_pull i).choose_spec

theorem pulled (h : Rows k p) : Rows k h.pull :=
  rows_pull (ground k p).val h h.extend

variable [Algebra E Ω]

theorem eval_pull (h : Rows k p) (x : I → Ω) (i : J) :
    aeval x (h.pull i) = aeval x (p i) := by
  have he (f : MvPolynomial I (ground k p)) :
      aeval x f = aeval x (map (ground k p).val.toRingHom f) := by
    induction f using MvPolynomial.induction_on with
    | C c => rw [map_C,aeval_C,aeval_C]; rfl
    | add _ _ l r => rw [map_add,map_add,map_add,l,r]
    | mul_X _ j l => rw [map_mul,map_mul,map_mul,l,map_X,aeval_X,aeval_X]
  rw [he,h.extend]

theorem same_pull (h : Rows k p) (x z : I → Ω) :
    Same (range h.pull) x z ↔ Same (range p) x z := by
  constructor
  · rintro hh _ ⟨i,rfl⟩
    rw [← h.eval_pull,← h.eval_pull]
    exact hh (mem_range_self i)
  · rintro hh _ ⟨i,rfl⟩
    rw [h.eval_pull,h.eval_pull]
    exact hh (mem_range_self i)

theorem space_pull (h : Rows k p) :
    space Ω h.pulled.closed h.pulled.graded = space Ω h.closed h.graded := by
  ext x
  exact h.same_pull x 0

theorem values_pull (h : Rows k p) (x : I → Ω) :
    (aeval x : MvPolynomial I (ground k p) →ₐ[(ground k p)] Ω) '' range h.pull =
      range ((aeval x : MvPolynomial I E →ₐ[E] Ω) ∘ p) := by
  rw [← Set.range_comp]
  exact congrArg Set.range (funext (h.eval_pull x))

end Rows
end Weighted.Hasse

end

/-!
# The dimension formula over the original constants

All fields here are actual intermediate fields obtained from the row
observations. In particular the equality between the dimension of the
translation space and the transcendence degree of the degree-zero part
uses no identification hypothesis about the coefficient field.
-/

noncomputable section
namespace Weighted.Hasse

open MvPolynomial Set Algebra Module

variable {I J k E Ω : Type} [Field k] [Field E] [Algebra k E] [Field Ω]
    [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω] [Fintype J]
    {p : J → MvPolynomial I E}

def observed (k : Type) [Field k] [Algebra k Ω] (p : J → MvPolynomial I E) (x : I → Ω) :=
  IntermediateField.adjoin k (range ((aeval x : MvPolynomial I E →ₐ[E] Ω) ∘ p))

theorem Rows.includes (h : Rows k p) (x : I → Ω) (a : ground k p) :
    algebraMap (ground k p) Ω a ∈ observed k p x := by
  have hc : ground k p ≤ (observed k p x).comap (IsScalarTower.toAlgHom k E Ω) := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    change algebraMap E Ω (constantCoeff (p i)) ∈ observed k p x
    by_cases hi : constantCoeff (p i) = 0
    · rw [hi,map_zero]; exact (observed k p x).zero_mem
    · have he := congrArg (aeval x : MvPolynomial I E →ₐ[E] Ω) (h.constant i hi)
      rw [aeval_C] at he
      rw [← he]
      exact IntermediateField.subset_adjoin k _ (mem_range_self i)
  exact hc a.property

variable [Fintype I] [LinearOrder I] [IsAlgClosed Ω]

theorem Rows.dimension (h : Rows k p) {x : I → Ω} (hx : AlgebraicIndependent E x) :
    trdeg k (observed k p x) + ↑(finrank Ω (space Ω h.closed h.graded)) =
      trdeg k (ground k p) + ↑(Fintype.card I) := by
  have hi : AlgebraicIndependent (ground k p) x :=
    hx.restrictScalars (algebraMap (ground k p) E).injective
  have hd := Weighted.Pivot.dimension_tower k h.pulled.closed h.pulled.graded hi
  rw [h.space_pull, Weighted.Fiber.values, h.values_pull] at hd
  unfold observed
  rw [← Weighted.Extract.same_field (E := ground k p) (h.includes x)]
  exact hd

/-- If the values have transcendence degree r, the number of pivots
is precisely the transcendence degree of the degree-zero field. -/
theorem Rows.pivot_count (h : Rows k p) {x : I → Ω} (hx : AlgebraicIndependent E x)
    (hf : trdeg k (observed k p x) = Cardinal.mk I) :
    ↑(Nat.card (Weighted.Pivot.positions (space Ω h.closed h.graded))) =
      trdeg k (ground k p) := by
  have hd := h.dimension hx
  rw [hf,Cardinal.mk_fintype, add_comm, Weighted.Pivot.rank] at hd
  exact Weighted.Pass.cancel_fin hd rfl (Cardinal.add_lt_aleph0_iff.mpr
    ⟨Cardinal.natCast_lt_aleph0,Cardinal.natCast_lt_aleph0⟩ |>.trans_eq' hd)

end Weighted.Hasse

end

/-!
# The actual number of independent row residues

The row expansion places every bounded test in the algebra generated by
the frame over k. The degree-box argument supplies enough independent
bounded tests, and the full residue algebra gives the reverse bound.
The conclusion is then transported to a field at a generic point.
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial Weighted.Hasse Module Algebra Set
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K Γ k U V I J E Ω : Type} [Field K] [Field k] [Field E] [Field Ω]
    [Algebra k E] [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω]
    [LinearOrderedCommGroupWithZero Γ] {u : Valuation K Γ}

def joint (y : U → E) (x : I → Ω) : U ⊕ I → Ω := Sum.elim (algebraMap E Ω ∘ y) x

theorem joint_independent {y : U → E} {x : I → Ω} (hy : AlgebraicIndependent k y)
    (hx : AlgebraicIndependent E x) : AlgebraicIndependent k (joint y x) := by
  have he : joint y x = Sum.elim x (algebraMap E Ω ∘ y) ∘ Equiv.sumComm U I := by
    funext i
    cases i <;> rfl
  rw [he]
  exact (hy.sumElim_comp hx).comp _ (Equiv.sumComm U I).injective

theorem joint_eval (y : U → E) (x : I → Ω) (p : MvPolynomial (U ⊕ I) k) :
    aeval x (slice (algebraMap k E) y p) = aeval (joint y x) p := by
  rw [aeval_eq_eval₂Hom,aeval_eq_eval₂Hom,slice_eval,IsScalarTower.algebraMap_eq k E Ω]
  rfl

theorem joint_dimension {y : U → E} {x : I → Ω} (hy : AlgebraicIndependent k y)
    (hx : AlgebraicIndependent E x) (p : J → MvPolynomial (U ⊕ I) k) :
    trdeg k (observed k (slice (algebraMap k E) y ∘ p) x) =
      trdeg k (adjoin k (range p)) := by
  let φ := (aeval (joint y x) : MvPolynomial (U ⊕ I) k →ₐ[k] Ω)
  have he : (aeval x : MvPolynomial I E →ₐ[E] Ω) ∘ (slice (algebraMap k E) y ∘ p) =
      φ ∘ p := funext fun i ↦ joint_eval y x (p i)
  have hh := ((adjoin k (range p)).equivMapOfInjective φ (joint_independent hy hx)).trdeg_eq
  rw [AlgHom.map_adjoin] at hh
  rw [observed,he,Set.range_comp,← trdeg_add_eq k (adjoin k (φ '' range p)),
    trdeg_eq_zero (R := adjoin k (φ '' range p)),add_zero,hh]

namespace Data

variable (r : Data u k) {s : K} {Y : I → MvPolynomial U K} {Z : I → MvPolynomial V K}
    {L : Submodule K (MvPolynomial I K)} [Fintype J] [DecidableEq J]
    {b : Basis J K L} {e : J → U ⊕ I →₀ ℕ}

def rowAlgebra (hs : s ≠ 0) (h : Wins u b Y s e) (hz : Prefer u L Y Z s) :=
  adjoin k (range (r.residue (noisy Z s) ∘ r.row hs h hz))

theorem row_le (hs : s ≠ 0) (h : Wins u b Y s e) (hz : Prefer u L Y Z s) :
    r.rowAlgebra hs h hz ≤ r.residues (noisy Z s) := by
  apply Algebra.adjoin_le
  rintro _ ⟨i,rfl⟩
  exact r.residue_mem _ _

theorem row_mem (hs : s ≠ 0) (h : Wins u b Y s e) (hz : Prefer u L Y Z s)
    (hy : Prefer u L Z Y s)
    (p : (r.test (noisy Z s)).integer) (hp : p.val ∈ L) :
    r.residue (noisy Z s) p ∈ r.rowAlgebra hs h hz := by
  let A := r.rowAlgebra hs h hz
  obtain ⟨c,hc⟩ := r.row_expand hs h hz hy p hp
  rw [hc]
  exact A.sum_mem fun i _ ↦ A.mul_mem (A.algebraMap_mem (c i))
    (Algebra.subset_adjoin (mem_range_self i))

variable [Fintype I] [Finite V] {d B : ℕ}
    {b' : Basis J K (restrictTotalDegree I K B)}

theorem row_trdeg (hs : s ≠ 0) (h : Wins u b' Y s e)
    (hz : Prefer u (restrictTotalDegree I K B) Y Z s)
    (hy : Prefer u (restrictTotalDegree I K B) Z Y s)
    (hr : 1 ≤ Fintype.card I) (hd : 1 ≤ d)
    (hb : Weighted.Chart.testDegree (Fintype.card I) d ≤ B)
    (hZ : ∀ j i, degreeOf j (Z i) ≤ d) :
    trdeg k (r.rowAlgebra hs h hz) = Cardinal.mk I := by
  have hle := r.row_le hs h hz
  apply le_antisymm ((trdeg_le_of_injective (Subalgebra.inclusion hle)
    (Subalgebra.inclusion_injective hle)).trans (r.residue_le (noisy Z s)))
  obtain ⟨f,hf,hi⟩ := r.independent_units (noisy Z s) (independent_noise Z hs)
    hr hd hb (noisy_degree Z s hd hZ)
  let A := r.rowAlgebra hs h hz
  let y : I → A := fun i ↦ ⟨_,r.row_mem hs h hz hy _ ((mem_restrictTotalDegree ..).mpr (hf i))⟩
  have hy' : AlgebraicIndependent k y := hi.of_comp A.val
  exact hy'.cardinalMk_le_trdeg

theorem row_observed {y : V → E} {x : I → Ω} (hY : AlgebraicIndependent k y)
    (hx : AlgebraicIndependent E x) (hs : s ≠ 0) (h : Wins u b' Y s e)
    (hz : Prefer u (restrictTotalDegree I K B) Y Z s)
    (hy : Prefer u (restrictTotalDegree I K B) Z Y s)
    (hr : 1 ≤ Fintype.card I) (hd : 1 ≤ d)
    (hb : Weighted.Chart.testDegree (Fintype.card I) d ≤ B)
    (hZ : ∀ j i, degreeOf j (Z i) ≤ d) :
    trdeg k (observed k (r.rowPoly (algebraMap k E) y hs h hz) x) = Cardinal.mk I := by
  exact (joint_dimension hY hx (r.residue (noisy Z s) ∘ r.row hs h hz)).trans
    (r.row_trdeg hs h hz hy hr hd hb hZ)

end Data
end Weighted.Gauss

end

/-!
# Polynomial equations for a pivot over the entire residue algebra

Shift the noise by a new vector. All polynomial coefficients in this
vector are residues of actual scalar tests. Thus the equations live over
the domain of test residues, before choosing any embedding in a field.
Evaluation at any one noise point is sufficient, by the fiber identity.
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial Set Weighted.Hasse Weighted.Embed

variable {I J U k E Ω K Γ R : Type} [Field k] [Field E] [Field Ω]
    [Algebra k E] [Algebra E Ω] [Field K] [LinearOrderedCommGroupWithZero Γ]
    [CommRing R] {u : Valuation K Γ}

theorem Data.shift_exists (r : Data u k) (Y : I → MvPolynomial U K) (s : K)
    (p : (r.test (noisy Y s)).integer) :
    ∃ q : MvPolynomial I (r.residues (noisy Y s)),
      map (r.residues (noisy Y s)).val.toRingHom q = shift (r.residue (noisy Y s) p) := by
  apply mem_range_map_iff_coeffs_subset.mpr
  intro c hc
  obtain ⟨d,_,rfl⟩ := mem_coeffs_iff.mp hc
  rw [r.derivative_residue]
  exact ⟨⟨_,r.residue_mem _ _⟩,rfl⟩

def realize (y : U → E) (z : I → E) (φ : R →+* MvPolynomial (U ⊕ I) k) : R →+* E :=
  (aeval (Sum.elim y z) : MvPolynomial (U ⊕ I) k →ₐ[k] E).toRingHom.comp φ

theorem realize_inj {y : U → E} {z : I → E} (hi : AlgebraicIndependent k (Sum.elim y z))
    {φ : R →+* MvPolynomial (U ⊕ I) k} (hφ : Function.Injective φ) :
    Function.Injective (realize y z φ) :=
  (algebraicIndependent_iff_injective_aeval.mp hi).comp hφ

theorem shift_at (y : U → E) (z : I → E) (v : I → Ω) (g : MvPolynomial (U ⊕ I) k) :
    eval₂Hom ((algebraMap E Ω).comp
      (aeval (Sum.elim y z) : MvPolynomial (U ⊕ I) k →ₐ[k] E).toRingHom) v (shift g) =
      aeval ((algebraMap E Ω ∘ z) + v) (slice (algebraMap k E) y g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp
  | add _ _ h l => rw [map_add,map_add,h,l,map_add,map_add]
  | mul_X _ i h =>
    rw [map_mul,map_mul,h,map_mul,map_mul]
    cases i <;> simp

theorem realized_at (y : U → E) (z : I → E) (v : I → Ω)
    (φ : R →+* MvPolynomial (U ⊕ I) k) {g : MvPolynomial (U ⊕ I) k}
    {q : MvPolynomial I R} (hq : map φ q = shift g) :
    eval₂Hom ((algebraMap E Ω).comp (realize y z φ)) v q =
      aeval ((algebraMap E Ω ∘ z) + v) (slice (algebraMap k E) y g) := by
  rw [← shift_at,← hq,eval₂Hom_map_hom]
  rfl

theorem described (y : U → E) (z : I → E)
    {g : J → MvPolynomial (U ⊕ I) k} {Q : J → MvPolynomial I R}
    {φ : R →+* MvPolynomial (U ⊕ I) k}
    (hc : Closed (range (slice (algebraMap k E) y ∘ g)))
    (hg : Graded (range (slice (algebraMap k E) y ∘ g)))
    (hQ : ∀ i, map φ (Q i) = shift (g i)) :
    Describes (space Ω hc hg) ((algebraMap E Ω).comp (realize y z φ)) Q := by
  intro v
  let w : I → Ω := algebraMap E Ω ∘ z
  have he : v ∈ space Ω hc hg ↔ Same (range (slice (algebraMap k E) y ∘ g)) (w+v) w := by
    rw [fiber hc hg,add_sub_cancel_left]
  rw [he]
  constructor
  · intro hv i
    rw [realized_at y z _ φ (hQ i),realized_at y z _ φ (hQ i),add_zero]
    exact hv (mem_range_self i)
  · rintro hv _ ⟨i,rfl⟩
    have h := hv i
    rw [realized_at y z _ φ (hQ i),realized_at y z _ φ (hQ i),add_zero] at h
    exact h

end Weighted.Gauss

end

/-!
# Equal valuations give the same equations over a common domain

This argument needs no geometric relation between the two charts.
For the application, the degree criterion on nested enlargements supplies
the equality of all valuations. A single scale suffices for this lemma.
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial Set

theorem factor_injective {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : A →+* C) (hf : Function.Surjective f)
    (h : ∀ x, f x ≠ 0 ↔ g x ≠ 0) :
    ∃ φ : B →+* C, Function.Injective φ ∧ ∀ x, φ (f x) = g x := by
  have he : ∀ x, f x = 0 ↔ g x = 0 := fun x ↦ not_iff_not.mp (h x)
  let g' : { θ : A →+* C // RingHom.ker f ≤ RingHom.ker θ } :=
    ⟨g,fun x hx ↦ RingHom.mem_ker.mpr ((he x).mp (RingHom.mem_ker.mp hx))⟩
  let φ := f.liftOfSurjective hf g'
  have hh (x) : φ (f x) = g x :=
    DFunLike.congr_fun (f.liftOfSurjective_comp hf g') x
  refine ⟨φ,(injective_iff_map_eq_zero φ).mpr ?_,hh⟩
  intro y
  obtain ⟨x,rfl⟩ := hf y
  rw [hh]
  exact (he x).mpr

namespace Data

variable {K Γ k U V I : Type} [Field K] [Field k]
    [LinearOrderedCommGroupWithZero Γ] {u : Valuation K Γ}
    (r : Data u k) {η : I → MvPolynomial U K} {θ : I → MvPolynomial V K}

/-- Reinterpret an integral test on an isometric chart. -/
def rechart (h : ∀ f : MvPolynomial I K, norm u (aeval η f) = norm u (aeval θ f)) :
    (r.test η).integer →+* (r.test θ).integer where
  toFun p := ⟨p.val,show r.test θ p.val ≤ 1 from (h p.val).ge.trans p.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem transfer_residues (h : ∀ f : MvPolynomial I K, norm u (aeval η f) = norm u (aeval θ f)) :
    ∃ φ : r.residues η →+* MvPolynomial V k, Function.Injective φ ∧
      ∀ (p : (r.test η).integer) (q : (r.test θ).integer), p.val = q.val →
        φ ⟨_,r.residue_mem η p⟩ = r.residue θ q := by
  let f : (r.test η).integer →+* r.residues η := (r.residue η).rangeRestrict
  let g := (r.residue θ).comp (r.rechart h)
  have he (p) : f p ≠ 0 ↔ g p ≠ 0 := by
    have hh : f p = 0 ↔ r.residue η p = 0 := ⟨fun e ↦ congrArg Subtype.val e,fun e ↦ Subtype.ext e⟩
    rw [ne_eq,hh,← ne_eq,r.residue_unit]
    change _ ↔ r.residue θ (r.rechart h p) ≠ 0
    rw [r.residue_unit,test_apply,h]
    rfl
  obtain ⟨φ,hφ,hf⟩ := factor_injective f g (r.residue η).rangeRestrict_surjective he
  refine ⟨φ,hφ,fun p q hp ↦ ?_⟩
  have hq : r.rechart h p = q := Subtype.ext hp
  exact (hf p).trans (congrArg (r.residue θ) hq)

variable {Y : I → MvPolynomial U K} {Z : I → MvPolynomial V K} {s : K}

theorem common_equations {J : Type}
    (h : ∀ f : MvPolynomial I K, norm u (aeval (noisy Y s) f) = norm u (aeval (noisy Z s) f))
    (p : J → (r.test (noisy Y s)).integer) (q : J → (r.test (noisy Z s)).integer)
    (he : ∀ i, (p i).val = (q i).val) :
    ∃ (Q : J → MvPolynomial I (r.residues (noisy Y s)))
      (φ : r.residues (noisy Y s) →+* MvPolynomial (V ⊕ I) k), Function.Injective φ ∧
      (∀ i, map (r.residues (noisy Y s)).val.toRingHom (Q i) =
        shift (r.residue (noisy Y s) (p i))) ∧
      (∀ i, map φ (Q i) = shift (r.residue (noisy Z s) (q i))) := by
  obtain ⟨φ,hφ,hφ'⟩ := r.transfer_residues h
  choose Q hQ using fun i ↦ r.shift_exists Y s (p i)
  refine ⟨Q,φ,hφ,hQ,fun i ↦ ?_⟩
  apply MvPolynomial.ext
  intro d
  have hc : coeff d (Q i) =
      (⟨_,r.residue_mem (noisy Y s) (r.derivative Y s (p i) d)⟩ : r.residues (noisy Y s)) := by
    apply Subtype.ext
    have e := congrArg (coeff d) (hQ i)
    rw [coeff_map,derivative_residue] at e
    exact e
  rw [coeff_map,hc,derivative_residue]
  apply hφ'
  simp only [derivative,he]

end Data
end Weighted.Gauss

end

/-!
# A sample with an optimal basis throughout its interval

Windows are generated by the mesh lemma. A second chart may be compared
by keeping exactly the same scalar rows, even when the two sets of
free coordinates are different.
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial Module Weighted.Hasse

variable {K Γ k U V I J E Ω : Type} [Field K] [Field k] [Field E] [Field Ω]
    [Algebra k E] [Algebra E Ω] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {B : ℕ} [Fintype J] [DecidableEq J]
    {b : Basis J K (restrictTotalDegree I K B)}
    {Y : I → MvPolynomial U K} {Z : I → MvPolynomial V K} {s : K}

structure Window (u : Valuation K Γ) (b : Basis J K (restrictTotalDegree I K B))
    (Y : I → MvPolynomial U K) (s : K) where
  col : J → U ⊕ I →₀ ℕ
  left : K
  right : K
  pos : right ≠ 0
  lt : u right < u s
  gt : u s < u left
  win : Wins u b Y s col
  winLeft : Wins u b Y left col
  winRight : Wins u b Y right col

namespace Window

theorem exists_mesh {F : Subfield K} {H : ℕ} {ρ : Γ} {q : ℤ} {a t : K}
    (hc : ∀ i, Over F (b i).val) (hy : ∀ i, Over F (Y i))
    (hH : (∑ j, (b j).val.totalDegree) ≤ H)
    (hf : Mesh.Discrete u F H.factorial ρ) (hp : 0 < ρ) (hl : ρ < 1)
    (h₁ : u a = ρ ^ (2*q)) (hm : u s = ρ ^ (2*q+1)) (h₂ : u t = ρ ^ (2*q+2)) :
    ∃ w : Window u b Y s, w.left = a ∧ w.right = t := by
  have hn₁ : a ≠ 0 := u.pos_iff.mp (by rw [h₁]; exact zpow_pos hp _)
  have hs : s ≠ 0 := u.pos_iff.mp (by rw [hm]; exact zpow_pos hp _)
  have hn₂ : t ≠ 0 := u.pos_iff.mp (by rw [h₂]; exact zpow_pos hp _)
  obtain ⟨e,_,he⟩ := attain_minor u b Y hs
  have hw : Wins u b Y s e := he
  have ha := hw.moves hs hn₁ hc hy hH (Mesh.factorial_safe hf hp hl hm h₁ le_rfl (by omega))
  have ht := hw.moves hs hn₂ hc hy hH (Mesh.factorial_safe hf hp hl hm h₂ (by omega) le_rfl)
  have hs₁ : u s < u a := by rw [hm,h₁,zpow_lt_zpow_iff_right_of_lt_one₀ hp hl]; omega
  have hs₂ : u t < u s := by rw [h₂,hm,zpow_lt_zpow_iff_right_of_lt_one₀ hp hl]; omega
  exact ⟨⟨e,a,t,hn₂,hs₂,hs₁,hw,ha,ht⟩,rfl,rfl⟩

variable (w : Window u b Y s)

include w in
theorem ne : s ≠ 0 := u.pos_iff.mp ((u.pos_iff.mpr w.pos).trans w.lt)

theorem left_ne : w.left ≠ 0 := u.pos_iff.mp ((u.pos_iff.mpr w.ne).trans w.gt)

structure Match (w : Window u b Y s) (Z : I → MvPolynomial V K) : Prop where
  left : Prefer u (restrictTotalDegree I K B) Y Z w.left
  right : Prefer u (restrictTotalDegree I K B) Y Z w.right
  equal : ∀ f : MvPolynomial I K, norm u (aeval (noisy Y s) f) = norm u (aeval (noisy Z s) f)

theorem self : w.Match Y := ⟨prefer_refl _ _ _ _,prefer_refl _ _ _ _,fun _ ↦ rfl⟩

variable {w}

theorem Match.forward (m : w.Match Z) : Prefer u (restrictTotalDegree I K B) Y Z s :=
  fun f _ ↦ (m.equal f).ge

theorem Match.back (m : w.Match Z) : Prefer u (restrictTotalDegree I K B) Z Y s :=
  fun f _ ↦ (m.equal f).le

def Match.tests (m : w.Match Z) (r : Data u k) := r.row w.ne w.win m.forward

def Match.polys (m : w.Match Z) (r : Data u k) (y : V → E) :=
  r.rowPoly (algebraMap k E) y w.ne w.win m.forward

theorem Match.pure (m : w.Match Z) (r : Data u k) (y : V → E) (i : J) :
    (m.polys r y i).IsHomogeneous (amount flag (w.col i)) :=
  (r.row_pure w.pos w.lt w.gt w.winLeft w.winRight m.left m.right w.ne w.win m.forward i).hom _ _

theorem Match.rows (m : w.Match Z) (r : Data u k) (y : V → E) :
    Rows k (m.polys r y) :=
  r.rowPoly_rows y w.pos w.lt w.gt w.winLeft w.winRight m.left m.right w.ne w.win m.forward m.back

def Match.plane (m : w.Match Z) (r : Data u k) (y : V → E) (Ω : Type) [Field Ω] [Algebra E Ω] :=
  space Ω (m.rows r y).closed (m.rows r y).graded

variable [Fintype I] [LinearOrder I] [Finite V] [IsAlgClosed Ω]
    [Algebra k Ω] [IsScalarTower k E Ω]

theorem Match.pivot_count {d : ℕ} (m : w.Match Z) (r : Data u k)
    {y : V → E} {x : I → Ω} (hy : AlgebraicIndependent k y)
    (hx : AlgebraicIndependent E x)
    (hr : 1 ≤ Fintype.card I) (hd : 1 ≤ d)
    (hb : Weighted.Chart.testDegree (Fintype.card I) d ≤ B)
    (hZ : ∀ j i, degreeOf j (Z i) ≤ d) :
    ↑(Nat.card (Weighted.Pivot.positions (m.plane r y Ω))) =
      Algebra.trdeg k (ground k (m.polys r y)) :=
  (m.rows r y).pivot_count hx (r.row_observed hy hx w.ne w.win m.forward m.back hr hd hb hZ)

end Window
end Weighted.Gauss

end

/-!
# The actual pivot set is independent of the chart

Use the common domain equations for the same scalar frame in two
realizations. Algebraic independence is required for the ambient
generic point, never for the chosen numerical center.
-/

noncomputable section
namespace Weighted.Gauss.Window

open MvPolynomial Module Weighted.Hasse Weighted.Pivot

variable {K Γ k U V W I J E Ω : Type} [Field K] [Field k] [Field E] [Field Ω]
    [Algebra k E] [Algebra E Ω] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {B : ℕ} [Fintype J] [DecidableEq J]
    {b : Basis J K (restrictTotalDegree I K B)}
    {Y : I → MvPolynomial U K} {Z : I → MvPolynomial V K} {Z' : I → MvPolynomial W K}
    {s : K} {w : Window u b Y s}

theorem Match.equations (m : w.Match Z) (r : Data u k)
    (y : V → E) (z : I → E) {A : Type} [CommRing A]
    {φ : A →+* MvPolynomial (V ⊕ I) k} {Q : J → MvPolynomial I A}
    (he : ∀ i, map φ (Q i) = shift (r.residue (noisy Z s) (m.tests r i))) :
    Weighted.Embed.Describes (m.plane r y Ω) ((algebraMap E Ω).comp (realize y z φ)) Q :=
  described (g := r.residue (noisy Z s) ∘ m.tests r) y z
    (m.rows r y).closed (m.rows r y).graded he

variable [LinearOrder I] [IsAlgClosed Ω]

theorem Match.stable (m : w.Match Z) (m' : w.Match Z') (r : Data u k)
    {y : V → E} {y' : W → E} {z z' : I → E} {x : I → Ω}
    (hy : AlgebraicIndependent k (Sum.elim y z))
    (hy' : AlgebraicIndependent k (Sum.elim y' z'))
    (hx : AlgebraicIndependent E x) :
    positions (m.plane r y Ω) = positions (m'.plane r y' Ω) := by
  have hh (f : MvPolynomial I K) :
      norm u (aeval (noisy Z s) f) = norm u (aeval (noisy Z' s) f) :=
    (m.equal f).symm.trans (m'.equal f)
  obtain ⟨Q,φ,hφ,h₁,h₂⟩ := r.common_equations hh (m.tests r) (m'.tests r) (fun _ ↦ rfl)
  have hL := m.equations (Ω := Ω) r y z h₁
  have hR := m'.equations (Ω := Ω) r y' z' h₂
  exact hL.equal hR (realize_inj hy (fun _ _ e ↦ Subtype.ext e)) (realize_inj hy' hφ) hx

end Weighted.Gauss.Window

end

/-!
# Testing every bounded polynomial in place of a chosen basis

The plane is characterized by all integral tests of bounded degree.
Consequently it does not depend on choices of minimizing columns.
-/

noncomputable section
namespace Weighted.Gauss.Window

open MvPolynomial Module Weighted.Hasse Set

variable {K Γ k U V I J J' E Ω : Type} [Field K] [Field k] [Field E] [Field Ω]
    [Algebra k E] [Algebra E Ω] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {B : ℕ} [Fintype J] [DecidableEq J]
    {b : Basis J K (restrictTotalDegree I K B)} {Y : I → MvPolynomial U K}
    {Z : I → MvPolynomial V K} {s : K} {w : Window u b Y s}

theorem Match.in_adjoin (m : w.Match Z) (r : Data u k) (y : V → E)
    (p : (r.test (noisy Z s)).integer) (hp : p.val.totalDegree ≤ B) :
    slice (algebraMap k E) y (r.residue (noisy Z s) p) ∈
      Algebra.adjoin E (range (m.polys r y)) := by
  obtain ⟨c,hc⟩ := r.slice_expand (algebraMap k E) y w.ne w.win m.forward m.back p
    ((mem_restrictTotalDegree ..).mpr hp)
  rw [hc]
  let A := Algebra.adjoin E (range (m.polys r y))
  exact A.sum_mem fun i _ ↦ A.mul_mem (A.algebraMap_mem (algebraMap k E (c i)))
    (Algebra.subset_adjoin (mem_range_self i))

theorem Match.test_deg (m : w.Match Z) (r : Data u k) (i : J) :
    (m.tests r i).val.totalDegree ≤ B :=
  (mem_restrictTotalDegree ..).mp (frame b Y w.col s i).property

theorem Match.plane_iff (m : w.Match Z) (r : Data u k) (y : V → E) (v : I → Ω) :
    v ∈ m.plane r y Ω ↔
      ∀ p : (r.test (noisy Z s)).integer, p.val.totalDegree ≤ B →
        aeval v (slice (algebraMap k E) y (r.residue (noisy Z s) p)) =
        aeval (0 : I → Ω) (slice (algebraMap k E) y (r.residue (noisy Z s) p)) := by
  change Same (range (m.polys r y)) v 0 ↔ _
  constructor
  · exact fun hv p hp ↦ (AlgHom.eqOn_adjoin_iff.mpr hv) (m.in_adjoin r y p hp)
  · rintro h _ ⟨i,rfl⟩
    exact h (m.tests r i) (m.test_deg r i)

theorem Match.canonical [Fintype J'] [DecidableEq J'] {b' : Basis J' K (restrictTotalDegree I K B)}
    {W : Type} {Y' : I → MvPolynomial W K} {w' : Window u b' Y' s}
    (m : w.Match Z) (m' : w'.Match Z) (r : Data u k) (y : V → E) :
    m.plane r y Ω = m'.plane r y Ω := by
  ext v
  rw [m.plane_iff,m'.plane_iff]

end Weighted.Gauss.Window

end

/-!
# Extracting residue directions from retained rows over the actual base

The retained list need not be a basis. A spanning formula for every
retained polynomial and the presence of the constant rows give equality
of the two fields of coefficients. The position comparison can then
be made over the common ambient extension, using the two dimension
formulas over k. No extra field-generation premise is required.
-/

noncomputable section

namespace Weighted.Hasse

open Set MvPolynomial Module Algebra Weighted.Pivot

variable {I J L k E Ω : Type} [Field k] [Field E] [Algebra k E]
    [Fintype J] {p : J → MvPolynomial I E} {f : L → MvPolynomial I E}

structure Retained (k : Type) [Field k] [Algebra k E]
    (p : J → MvPolynomial I E) (f : L → MvPolynomial I E) : Prop where
  span : ∀ l, ∃ c : J → k, f l = ∑ j, C (algebraMap k E (c j)) * p j
  constants : ∀ j, constantCoeff (p j) ≠ 0 → p j ∈ range f

namespace Retained

theorem ground_eq (h : Retained k p f) : ground k f = ground k p := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨l,rfl⟩
    obtain ⟨c,hc⟩ := h.span l
    rw [Function.comp_apply,hc,map_sum]
    apply (ground k p).sum_mem
    intro j _
    rw [map_mul,constantCoeff_C]
    exact (ground k p).mul_mem ((ground k p).algebraMap_mem _) (ground_constant k p j)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j,rfl⟩
    rw [Function.comp_apply]
    by_cases hz : constantCoeff (p j) = 0
    · rw [hz]
      exact (ground k f).zero_mem
    obtain ⟨i,hi⟩ := h.constants _ hz
    rw [← hi]
    exact ground_constant k f i

theorem generated (h : Retained k p f) : range f ⊆ Algebra.adjoin E (range p) := by
  rintro _ ⟨l,rfl⟩
  obtain ⟨c,hc⟩ := h.span l
  rw [hc]
  let A := Algebra.adjoin E (range p)
  exact A.sum_mem fun j _ ↦ A.mul_mem (A.algebraMap_mem _) (Algebra.subset_adjoin (mem_range_self j))

variable [Fintype L] [Fintype I] [LinearOrder I] [Field Ω] [Algebra k Ω] [Algebra E Ω]
    [IsScalarTower k E Ω] [IsAlgClosed Ω]

theorem trdeg_eq (h : Retained k p f) (hp : Rows k p) (hf : Rows k f)
    {x : I → Ω} (hx : AlgebraicIndependent E x)
    (ht : trdeg k (observed k p x) = Cardinal.mk I)
    (ho : positions (space Ω hf.closed hf.graded) ⊆ positions (space Ω hp.closed hp.graded)) :
    trdeg k (observed k f x) = Cardinal.mk I := by
  have e := Weighted.Pivot.compare (Weighted.Pass.antitone hp.closed hp.graded
    hf.closed hf.graded h.generated) ho
  have hd := hf.dimension hx
  rw [h.ground_eq, ← e, ← hp.dimension hx, ht] at hd
  exact Weighted.Pass.cancel_fin hd rfl (by
    rw [Cardinal.mk_fintype]
    exact Cardinal.add_lt_aleph0_iff.mpr
      ⟨Cardinal.natCast_lt_aleph0,Cardinal.natCast_lt_aleph0⟩)

theorem select (h : Retained k p f) (hp : Rows k p) (hf : Rows k f)
    {x : I → Ω} (hx : AlgebraicIndependent E x)
    (ht : trdeg k (observed k p x) = Cardinal.mk I)
    (ho : positions (space Ω hf.closed hf.graded) ⊆ positions (space Ω hp.closed hp.graded)) :
    ∃ g : I → L, AlgebraicIndependent k
      ((aeval x : MvPolynomial I E →ₐ[E] Ω) ∘ f ∘ g) := by
  obtain ⟨g,hm,hi⟩ := Weighted.Extract.select _ (h.trdeg_eq hp hf hx ht ho)
  choose j hj using hm
  exact ⟨j, (show (aeval x : MvPolynomial I E →ₐ[E] Ω) ∘ f ∘ j = g from funext hj).symm ▸ hi⟩

end Retained
end Weighted.Hasse

end

/-!
# Optimal minor slopes decrease at every actual profile break

Here a smaller multiplicative scale means finer precision, hence a
smaller slope. If the two slopes agree, a single column set can be used
at both samples and both pairs of endpoints.
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial Module

variable {Γ K U I J : Type} [LinearOrderedCommGroupWithZero Γ] [Field K]
    {u : Valuation K Γ} {s t : K}

theorem slope_order {C D S T : Γ} {i j : ℕ} (hd : 0 < D)
    (ht : 0 < T) (hlt : T < S)
    (hs : D * S^j ≤ C * S^i) (ht' : C * T^i ≤ D * T^j) :
    j ≤ i := by
  have hs' := ht.trans hlt
  by_contra! h
  have he : j = (j-i)+i := (Nat.sub_add_cancel h.le).symm
  rw [he,pow_add,← mul_assoc] at hs ht'
  have h₁ := (mul_le_mul_iff_of_pos_right (pow_pos hs' _)).mp hs
  have h₂ := (mul_le_mul_iff_of_pos_right (pow_pos ht _)).mp ht'
  have h₃ := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt ht.le (Nat.sub_ne_zero_of_lt h)) hd
  exact h₃.not_ge (h₁.trans h₂)

variable [Fintype J] [DecidableEq J] {L : Submodule K (MvPolynomial I K)}
    {b : Basis J K L} {Y : I → MvPolynomial U K} {e f : J → U ⊕ I →₀ ℕ}

theorem Wins.compare (h : Wins u b Y s e) (f : J → U ⊕ I →₀ ℕ) :
    u (minor Y 1 (L.subtype ∘ b) f).det * (u s)^slope f ≤
      u (minor Y 1 (L.subtype ∘ b) e).det * (u s)^slope e := by
  have he := minor_le u b Y s f
  rwa [h,minor_scale Y s _ f,minor_scale Y s _ e,u.map_mul,u.map_mul,
    u.map_pow,u.map_pow] at he

theorem Wins.slope_le (hs : Wins u b Y s e) (ht : Wins u b Y t f)
    (h : t ≠ 0) (hlt : u t < u s) : slope f ≤ slope e :=
  slope_order (u.pos_iff.mpr (ht.base h)) (u.pos_iff.mpr h) hlt (hs.compare f) (ht.compare e)

theorem Wins.copy (hs : Wins u b Y s e) (hne : s ≠ 0) (he : slope e = slope f)
    (ht : Wins u b Y t f) : Wins u b Y t e := by
  have hc := hs.compare f
  rw [he] at hc
  have hh := (mul_le_mul_iff_of_pos_right (pow_pos (u.pos_iff.mpr hne) _)).mp hc
  apply le_antisymm _ (minor_le u b Y t e)
  rw [ht,minor_scale Y t _ f,minor_scale Y t _ e,u.map_mul,u.map_mul,u.map_pow,u.map_pow,he]
  exact mul_le_mul_of_nonneg_right hh zero_le'

namespace Window

variable {B : ℕ} {b' : Basis J K (restrictTotalDegree I K B)}

theorem slope_mono (w : Window u b' Y s) (w' : Window u b' Y t)
    (h : u t < u s) : slope w'.col ≤ slope w.col :=
  w.win.slope_le w'.win w'.ne h

theorem bound (w : Window u b' Y s) : slope w.col ≤ Fintype.card J * B := by
  have hv := slope_le Y s _ _ (w.win.ne_zero b' Y w.col w.ne)
  apply hv.trans
  calc
    _ ≤ ∑ _j : J, B := Finset.sum_le_sum fun j _ ↦ (mem_restrictTotalDegree ..).mp (b' j).property
    _ = _ := by simp

def replace (w : Window u b' Y s) (w' : Window u b' Y t)
    (h : slope w.col = slope w'.col) : Window u b' Y t :=
  ⟨w.col,w'.left,w'.right,w'.pos,w'.lt,w'.gt,
    w.win.copy w.ne h w'.win,w.win.copy w.ne h w'.winLeft,w.win.copy w.ne h w'.winRight⟩

end Window
end Weighted.Gauss

end
