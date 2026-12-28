import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Valuation.Integers
import WeightedEdmonds.Valuation.Derivatives
import WeightedEdmonds.Valuation.Residue

/-!
# Primitive identities and independent residues

Normalize an exact scalar identity by one of its coefficients, and prove
that some coefficient of the resulting univariate relation is a unit at
a tuple with algebraically independent residues. Sections 10, 16 and 20.
-/

noncomputable section

namespace Weighted.Transfer

open MvPolynomial

variable {K σ Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (u : Valuation K Γ)

/-- The coefficient set of a nonzero nested polynomial has an element
of maximal absolute value. -/
theorem max_coefficient (Q : Polynomial (MvPolynomial σ K)) (hn : Q ≠ 0) :
    ∃ (j : ℕ) (e : σ →₀ ℕ), coeff e (Q.coeff j) ≠ 0 ∧
      ∀ i d, u (coeff d (Q.coeff i)) ≤ u (coeff e (Q.coeff j)) := by
  classical
  let s := Q.support.biUnion fun i ↦ (Q.coeff i).coeffs
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hn
    obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hi)
    exact Finset.biUnion_nonempty.mpr
      ⟨i, hi, coeff d (Q.coeff i), mem_coeffs_iff.mpr ⟨d, hd, rfl⟩⟩
  obtain ⟨x, hx, hxmax⟩ := Finset.exists_max_image s u hs
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨e, he, rfl⟩ := mem_coeffs_iff.mp hj
  refine ⟨j, e, mem_support_iff.mp he, ?_⟩
  intro i d
  by_cases h : coeff d (Q.coeff i) = 0
  · rw [h, u.map_zero]
    exact zero_le'
  have hne : Q.coeff i ≠ 0 := fun he ↦ h (by rw [he, coeff_zero])
  apply hxmax
  exact Finset.mem_biUnion.mpr ⟨i, Polynomial.mem_support_iff.mpr hne,
    mem_coeffs_iff.mpr ⟨d, mem_support_iff.mpr h, rfl⟩⟩

end Weighted.Transfer

end

/-!
# Greedy pivots, inheritance and the dimension formula

A pivot is a possible first nonzero position. This definition makes
inheritance immediate under an order-preserving coordinate projection.
-/

noncomputable section

namespace Weighted.Pivot

open Module Set Weighted.Fiber Weighted.Hasse Algebra

variable {I J Ω : Type} [Field Ω] [LinearOrder I] [LinearOrder J]

def positions (D : Submodule Ω (I → Ω)) : Set I :=
  {i | ∃ u ∈ D, u i ≠ 0 ∧ ∀ j, j < i → u j = 0}

/-- If a coordinate is a nonpivot after restriction, it already was one. -/
theorem inherit {D : Submodule Ω (I → Ω)} {C : Submodule Ω (J → Ω)}
    {φ : J → I} (hφ : StrictMono φ) (hp : ∀ u ∈ D, u ∘ φ ∈ C)
    {j : J} (hj : φ j ∈ positions D) : j ∈ positions C := by
  obtain ⟨u, hu, hne, h⟩ := hj
  exact ⟨_, hp u hu, hne, fun i hi ↦ h _ (hφ hi)⟩

/-- If lower coordinates determine the vector, no upper coordinate
can be a pivot, provided all lower positions come first. -/
theorem low {D : Submodule Ω (I → Ω)} {L : Set I}
    (hL : ∀ i ∈ L, ∀ j ∉ L, i < j)
    (hd : ∀ u ∈ D, (∀ i ∈ L, u i = 0) → u = 0) : positions D ⊆ L := by
  rintro i ⟨u, hu, hn, h⟩
  by_contra hi
  exact hn (congrFun (hd u hu fun j hj ↦ h j (hL j hj i hi)) i)

variable [Fintype I]

theorem inj (D : Submodule Ω (I → Ω)) :
    Function.Injective (proj D (positions D)) := by
  classical
  intro u v huv
  apply Subtype.ext
  by_contra hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  let s := Finset.univ.filter (fun j ↦ u.val j ≠ v.val j)
  obtain ⟨j, hj, hm⟩ := s.exists_min_image id
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hne' : u.val j ≠ v.val j := (Finset.mem_filter.mp hj).2
  have hp : j ∈ positions D := by
    refine ⟨_, D.sub_mem u.property v.property, sub_ne_zero.mpr hne', fun k hk ↦ ?_⟩
    apply sub_eq_zero.mpr
    by_contra hh
    exact (not_le_of_gt hk) (hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩))
  exact hne' (congrFun huv ⟨j,hp⟩)

theorem surj (D : Submodule Ω (I → Ω)) :
    Function.Surjective (proj D (positions D)) := by
  classical
  intro w
  have step (s : Finset (positions D)) :
      ∃ u : D, ∀ j ∈ s, u.val j.val = w j := by
    induction s using Finset.induction_on_max with
    | h0 => exact ⟨0, by simp⟩
    | step i s hi ih =>
      obtain ⟨v,hv⟩ := ih
      obtain ⟨u,hu,hn,h⟩ := i.property
      let c := (w i - v.val i.val) / u i.val
      refine ⟨v + c • (⟨u,hu⟩ : D), ?_⟩
      intro j hj
      change v.val j.val + c * u j.val = w j
      rcases Finset.mem_insert.mp hj with hji | hjs
      · subst j
        rw [show c * u i.val = w i - v.val i.val from div_mul_cancel₀ _ hn,
          add_sub_cancel]
      · rw [h j.val (hi j hjs), mul_zero, add_zero, hv j hjs]
  obtain ⟨v,hv⟩ := step Finset.univ
  exact ⟨v, funext fun j ↦ hv j (Finset.mem_univ _)⟩

theorem rank (D : Submodule Ω (I → Ω)) :
    finrank Ω D = Nat.card (positions D) := by
  classical
  let e := LinearEquiv.ofBijective (proj D (positions D)) ⟨inj D, surj D⟩
  rw [e.finrank_eq, finrank_pi, Nat.card_eq_fintype_card]

theorem compare {C D : Submodule Ω (I → Ω)} (h : C ≤ D)
    (hp : positions D ⊆ positions C) : C = D := by
  apply Submodule.eq_of_le_of_finrank_eq h
  apply le_antisymm (Submodule.finrank_mono h)
  rw [rank, rank]
  exact Nat.card_le_card_of_injective (Set.inclusion hp) (Set.inclusion_injective hp)

variable {E : Type} [Field E] [Algebra E Ω] [IsAlgClosed Ω]

/-- The effective number of independent observations over their
coefficient field is the codimension of the stabilizer. -/
theorem dimension {S : Set (MvPolynomial I E)} (hc : Closed S) (hg : Graded S)
    {u : I → Ω} (hu : AlgebraicIndependent E u) :
    trdeg E (values S u) + ↑(finrank Ω (space Ω hc hg)) = ↑(Fintype.card I) := by
  classical
  let D := space Ω hc hg
  have h := Weighted.Fiber.count hc hg hu (positions D) ⟨inj D, surj D⟩
  rw [rank, Nat.card_eq_fintype_card]
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype] at h
  exact h

theorem dimension_tower (k : Type) [Field k] [Algebra k E] [Algebra k Ω]
    [IsScalarTower k E Ω] {S : Set (MvPolynomial I E)} (hc : Closed S) (hg : Graded S)
    {u : I → Ω} (hu : AlgebraicIndependent E u) :
    trdeg k (values S u) + ↑(finrank Ω (space Ω hc hg)) =
      trdeg k E + ↑(Fintype.card I) := by
  rw [← trdeg_add_eq k E, add_assoc, dimension hc hg hu]

end Weighted.Pivot

end

/-!
# Evaluating primitive polynomials at independent residues

The two residue maps below send an integral element to a nonzero residue
exactly when its multiplicative valuation is one. They can have different
targets, related by extension of the residue field. The results apply to
valuations on observation rings as well as fields.
-/

noncomputable section

namespace Weighted.Transfer

open MvPolynomial

variable {K R σ Γ : Type*} [Field K] [CommRing R] [LinearOrderedCommGroupWithZero Γ]
  (u : Valuation K Γ) (v : Valuation R Γ)
  {k B : Type*} [Field k] [CommRing B] [Algebra k B]

/-- Lift a polynomial with integral coefficients to the valuation ring. -/
theorem lift_integral {P : MvPolynomial σ K} (hp : ∀ d, u (coeff d P) ≤ 1) :
    ∃ A : MvPolynomial σ u.integer, map u.integer.subtype A = P := by
  change P ∈ Set.range (MvPolynomial.map u.integer.subtype)
  rw [mem_range_map_iff_coeffs_subset]
  intro a ha
  obtain ⟨d, _, rfl⟩ := mem_coeffs_iff.mp ha
  exact ⟨⟨_, hp d⟩, rfl⟩

/-- A pair of compatible residue maps and a scalar embedding on the big
rings. The kernel criterion records the valuation ideal. -/
structure Reduction (k B : Type*) [Field k] [CommRing B] [Algebra k B] where
  scalar : K →+* R
  isometry : ∀ x, v (scalar x) = u x
  small : u.integer →+* k
  big : v.integer →+* B
  small_unit : ∀ x, small x ≠ 0 ↔ u x = 1
  big_unit : ∀ y, big y ≠ 0 ↔ v y = 1
  compat : ∀ x : u.integer,
    big ⟨scalar x, show v (scalar x) ≤ 1 by rw [isometry]; exact x.property⟩ =
      algebraMap k B (small x)

namespace Reduction

variable {u v} (r : Reduction u v k B)

/-- The induced embedding of valuation rings. -/
def scalars : u.integer →+* v.integer :=
  r.scalar.restrict _ _ fun x h ↦ (v.mem_integer_iff _).mpr
    (by rw [r.isometry]; exact h)

/-- Evaluate before or after reducing the coefficients. -/
theorem eval_reduce (y : σ → v.integer) (A : MvPolynomial σ u.integer) :
    r.big (eval₂Hom r.scalars y A) = aeval (r.big ∘ y) (map r.small A) := by
  have hi : r.big.comp (eval₂Hom r.scalars y) =
      (aeval (r.big ∘ y) : MvPolynomial σ k →ₐ[k] B).toRingHom.comp (map r.small) := by
    ext
    · simp only [RingHom.comp_apply, eval₂Hom_C, map_C, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_C]
      exact r.compat _
    · simp
  exact DFunLike.congr_fun hi A

/-- Independent residues imply that an integral polynomial with one
unit coefficient has unit evaluation. -/
theorem eval_unit (y : σ → v.integer) (hi : AlgebraicIndependent k (r.big ∘ y))
    (P : MvPolynomial σ K) (hp : ∀ d, u (coeff d P) ≤ 1)
    (hu : ∃ d, u (coeff d P) = 1) :
    v (eval₂Hom r.scalar (fun i ↦ (y i : R)) P) = 1 := by
  obtain ⟨A, rfl⟩ := lift_integral u hp
  obtain ⟨d, hd⟩ := hu
  have hne : map r.small A ≠ 0 := by
    intro hz
    rw [coeff_map] at hd
    have hs : r.small (coeff d A) ≠ 0 := (r.small_unit _).mpr hd
    exact hs (by rw [← coeff_map, hz, coeff_zero])
  have hbu : r.big (eval₂Hom r.scalars y A) ≠ 0 := by
    rw [r.eval_reduce]
    exact fun h ↦ hne (hi.eq_zero_of_aeval_eq_zero _ h)
  have he : (eval₂Hom r.scalar (fun i ↦ (y i : R))).comp (map u.integer.subtype) =
      v.integer.subtype.comp (eval₂Hom r.scalars y) := by
    ext
    · simp only [RingHom.comp_apply, map_C, eval₂Hom_C]
      rfl
    · simp
  rw [← RingHom.comp_apply, he]
  exact (r.big_unit _).mp hbu

end Reduction

end Weighted.Transfer

end

/-!
# Extracting an independent sublist

A fixed coefficient field E can be included by assuming that the
observations already generate it over k (the degree-zero tests).
For a generated field whose transcendence degree equals the number of
placeholders, independent observations can be selected from the actual
list. Finiteness of the list is not needed for this implication.
-/

noncomputable section

namespace Weighted.Extract

open Algebra Set
open scoped IntermediateField.algebraAdjoinAdjoin

variable {k E Ω I : Type} [Field k] [Field E] [Field Ω] [Algebra k Ω]

theorem gen_all (k : Type) [Field k] [Algebra k Ω] (S : Set Ω) :
    Algebra.adjoin k ((Algebra.adjoin k S).val ⁻¹' S) = ⊤ := by
  let A := Algebra.adjoin k S
  apply Subalgebra.map_injective (f := A.val) (fun _ _ h ↦ Subtype.ext h)
  have he : A.val '' (A.val ⁻¹' S) = S := by
    refine Set.Subset.antisymm (Set.image_preimage_subset _ _) ?_
    exact fun x hx ↦ ⟨⟨x, Algebra.subset_adjoin hx⟩, hx, rfl⟩
  rw [AlgHom.map_adjoin, he]
  ext x
  constructor
  · intro hx
    exact ⟨⟨x,hx⟩, trivial, rfl⟩
  · rintro ⟨a, _, rfl⟩
    exact a.property

theorem select (S : Set Ω)
    (ht : trdeg k (IntermediateField.adjoin k S) = Cardinal.mk I) :
    ∃ g : I → Ω, (∀ i, g i ∈ S) ∧ AlgebraicIndependent k g := by
  let A := Algebra.adjoin k S
  let B := A.val ⁻¹' S
  haveI : Algebra.IsAlgebraic (Algebra.adjoin k B) A := by
    constructor
    intro x
    have hx : x ∈ Algebra.adjoin k B := by
      rw [show Algebra.adjoin k B = ⊤ from gen_all k S]
      exact trivial
    exact isAlgebraic_algebraMap (⟨x, hx⟩ : Algebra.adjoin k B)
  have hd : trdeg k A = Cardinal.mk I := by
    rw [← trdeg_add_eq k A, trdeg_eq_zero (R := A), add_zero] at ht
    exact ht
  obtain ⟨T, hT, hi⟩ := exists_isTranscendenceBasis_subset (R := k) B
  obtain ⟨e⟩ := Cardinal.eq.mp (hi.cardinalMk_eq_trdeg.trans hd).symm
  exact ⟨A.val ∘ (Subtype.val ∘ e), fun i ↦ hT (e i).property,
    (hi.1.comp e e.injective).map' (f := A.val) (fun _ _ h ↦ Subtype.ext h)⟩

variable [Algebra k E] [Algebra E Ω] [IsScalarTower k E Ω]

theorem same_field {S : Set Ω}
    (hc : ∀ a : E, algebraMap E Ω a ∈ IntermediateField.adjoin k S) :
    (IntermediateField.adjoin E S).restrictScalars k = IntermediateField.adjoin k S := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_subfield E S
    · rintro _ ⟨a,rfl⟩
      exact hc a
    · exact IntermediateField.subset_adjoin k S
  · exact IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin E S)

end Weighted.Extract

end

/-!
# Lifting independent residues and comparing transcendence degrees

Given the compatible residue maps of WUnits, no assumption on ramification
or on the size of the fields is required for the individual inequality.
When the outer degrees in a tower agree, both inequalities are sharp.
-/

noncomputable section

namespace Weighted.Transfer.Reduction

open MvPolynomial Algebra

universe u

variable {K R σ Γ : Type*} [Field K] [CommRing R] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation R Γ} {u₀ : Valuation K Γ}
    {k B : Type*} [Field k] [CommRing B] [Algebra k B]
    (r : Reduction u₀ v k B)

/-- Lift independent residues through the reduction by comparing the
image of a maximal coefficient of each hypothetical polynomial relation. -/
theorem lift_independent [Algebra K R] (hsc : r.scalar = algebraMap K R)
    {y : σ → v.integer} (hi : AlgebraicIndependent k (r.big ∘ y)) :
    AlgebraicIndependent K (fun i ↦ (y i : R)) := by
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hn
  obtain ⟨e, he, hm⟩ := Finset.exists_max_image p.support (fun d ↦ u₀ (coeff d p))
    (support_nonempty.mpr hn)
  let a := coeff e p
  have ha : 0 < u₀ a := u₀.pos_iff.mpr (mem_support_iff.mp he)
  have hle (d : σ →₀ ℕ) : u₀ (coeff d p) ≤ u₀ a := by
    by_cases hd : d ∈ p.support
    · exact hm d hd
    · rw [mem_support_iff, not_not] at hd
      rw [hd, u₀.map_zero]
      exact ha.le
  have hs (d : σ →₀ ℕ) : u₀ (coeff d (C a⁻¹ * p)) ≤ 1 := by
    rw [coeff_C_mul, u₀.map_mul, u₀.map_inv]
    exact (inv_mul_le_iff₀ ha).mpr (by rw [mul_one]; exact hle d)
  have hunit : u₀ (coeff e (C a⁻¹ * p)) = 1 := by
    rw [coeff_C_mul, u₀.map_mul, u₀.map_inv]
    exact inv_mul_cancel₀ ha.ne'
  have h := r.eval_unit y hi _ hs ⟨e, hunit⟩
  rw [hsc, ← aeval_eq_eval₂Hom, map_mul, hp, mul_zero, v.map_zero] at h
  exact zero_ne_one h

end Weighted.Transfer.Reduction

end

/-!
# Coefficientwise Gauss valuation

Build the multiplicative valuation on a multivariate polynomial ring
from the coefficient maximum. The proof of multiplicativity uses reduction
of two primitive integral polynomials. No completeness or discreteness is
needed. The value group is the same before and after adjoining variables.
-/

noncomputable section

namespace Weighted.Gauss

open MvPolynomial

variable {K Γ k U : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]

structure Data (u : Valuation K Γ) (k : Type) [Field k] where
  red : u.integer →+* k
  onto : Function.Surjective red
  unit : ∀ x : u.integer, red x ≠ 0 ↔ u x = 1

variable (u : Valuation K Γ)

def norm (p : MvPolynomial U K) : Γ :=
  p.support.sup (fun a ↦ u (coeff a p))

theorem norm_le_iff {p : MvPolynomial U K} {c : Γ} :
    norm u p ≤ c ↔ ∀ a, u (coeff a p) ≤ c := by
  rw [norm, Finset.sup_le_iff]
  constructor
  · intro h a
    by_cases ha : a ∈ p.support
    · exact h a ha
    · rw [mem_support_iff, not_not] at ha
      rw [ha, u.map_zero]
      exact zero_le'
  · exact fun h a _ ↦ h a

theorem coeff_le (p : MvPolynomial U K) (a : U →₀ ℕ) :
    u (coeff a p) ≤ norm u p :=
  (norm_le_iff u).mp le_rfl a

@[simp] theorem norm_zero : norm u (0 : MvPolynomial U K) = 0 := by
  refine le_antisymm ((norm_le_iff u).mpr (fun a ↦ ?_)) zero_le'
  rw [coeff_zero, u.map_zero]

theorem attains (p : MvPolynomial U K) : ∃ a, norm u p = u (coeff a p) := by
  by_cases h : p = 0
  · exact ⟨0, by rw [h, norm_zero, coeff_zero, u.map_zero]⟩
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_sup p.support (support_nonempty.mpr h)
    (fun d ↦ u (coeff d p))
  exact ⟨a,ha⟩

theorem positive {p : MvPolynomial U K} (hp : p ≠ 0) : 0 < norm u p := by
  obtain ⟨a,ha⟩ := support_nonempty.mpr hp
  exact (u.pos_iff.mpr (mem_support_iff.mp ha)).trans_le (coeff_le u p a)

theorem norm_add (p q : MvPolynomial U K) :
    norm u (p+q) ≤ max (norm u p) (norm u q) := by
  apply (norm_le_iff u).mpr
  intro a
  rw [coeff_add]
  exact (u.map_add _ _).trans (max_le_max (coeff_le u _ _) (coeff_le u _ _))

@[simp] theorem norm_C (x : K) : norm u (C x : MvPolynomial U K) = u x := by
  classical
  refine le_antisymm ((norm_le_iff u).mpr ?_) ?_
  · intro a
    rw [coeff_C]
    split
    · exact le_rfl
    · rw [u.map_zero]
      exact zero_le'
  · simpa using (coeff_le u (C x : MvPolynomial U K) 0)

theorem norm_C_mul (x : K) (p : MvPolynomial U K) :
    norm u (C x * p) = u x * norm u p := by
  apply le_antisymm
  · refine (norm_le_iff u).mpr fun a ↦ ?_
    rw [coeff_C_mul, u.map_mul]
    exact mul_le_mul_of_nonneg_left (coeff_le u p a) zero_le'
  · obtain ⟨a,h⟩ := attains u p
    rw [h, ← u.map_mul, ← coeff_C_mul]
    exact coeff_le _ _ _

theorem normalized {p : MvPolynomial U K} (hp : p ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ norm u (C c * p) = 1 := by
  obtain ⟨a,ha⟩ := attains u p
  have h := positive u hp
  rw [ha] at h
  refine ⟨(coeff a p)⁻¹, inv_ne_zero (u.pos_iff.mp h), ?_⟩
  rw [norm_C_mul, ha, u.map_inv, inv_mul_cancel₀ h.ne']

variable {u} (r : Data u k)

theorem integral (p : MvPolynomial U u.integer) : norm u (map u.integer.subtype p) ≤ 1 := by
  apply (norm_le_iff u).mpr
  intro a
  rw [coeff_map]
  exact (coeff a p).property

theorem lift {p : MvPolynomial U K} (hp : norm u p ≤ 1) :
    ∃ q : MvPolynomial U u.integer, map u.integer.subtype q = p :=
  Weighted.Transfer.lift_integral u ((norm_le_iff u).mp hp)

theorem red_nonzero (p : MvPolynomial U u.integer) :
    map r.red p ≠ 0 ↔ norm u (map u.integer.subtype p) = 1 := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := support_nonempty.mpr h
    have he := mem_support_iff.mp ha
    rw [coeff_map, r.unit] at he
    apply le_antisymm (integral _)
    have hb := coeff_le u (map u.integer.subtype p) a
    rw [coeff_map] at hb
    exact he.ge.trans hb
  intro h
  obtain ⟨a,ha⟩ := attains u (map u.integer.subtype p)
  rw [h, coeff_map] at ha
  have hn := (r.unit _).mpr ha.symm
  exact fun he ↦ hn (by rw [← coeff_map, he, coeff_zero])

include r in
theorem unit_mul {p q : MvPolynomial U K} (hp : norm u p = 1) (hq : norm u q = 1) :
    norm u (p*q) = 1 := by
  obtain ⟨P,rfl⟩ := lift hp.le
  obtain ⟨Q,rfl⟩ := lift hq.le
  rw [← map_mul, ← red_nonzero r, map_mul]
  exact mul_ne_zero ((red_nonzero r P).mpr hp) ((red_nonzero r Q).mpr hq)

include r in
theorem norm_mul (p q : MvPolynomial U K) : norm u (p*q) = norm u p * norm u q := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  obtain ⟨c,hc,he⟩ := normalized u hp
  obtain ⟨d,hd,hg⟩ := normalized u hq
  have h := unit_mul r he hg
  rw [mul_mul_mul_comm, ← map_mul, norm_C_mul] at h
  rw [norm_C_mul] at he hg
  apply mul_left_cancel₀ (u.pos_iff.mpr (mul_ne_zero hc hd)).ne'
  rw [h, u.map_mul, mul_mul_mul_comm, he, hg, one_mul]

def Data.val (r : Data u k) (U : Type) : Valuation (MvPolynomial U K) Γ where
  toFun := norm u
  map_zero' := norm_zero u
  map_one' := by simpa using norm_C (U := U) u 1
  map_mul' := norm_mul r
  map_add_le_max' := norm_add u

end Weighted.Gauss

end

/-!
# The entire algebra of test residues

The integral tests are defined by Gauss valuation after polynomial
substitution. Their image under reduction is a subalgebra whose
transcendence degree is at most the number of test variables.
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial Algebra

variable {K Γ k U I : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ}

def inc (u : Valuation K Γ) (U : Type) := MvPolynomial.map (σ := U) u.integer.subtype

theorem inc_injective : Function.Injective (inc u U) :=
  map_injective _ u.integer.subtype_injective

namespace Data

variable (r : Data u k) (η : I → MvPolynomial U K)

/-- The valuation of a polynomial test evaluated on the tuple η. -/
def test : Valuation (MvPolynomial I K) Γ :=
  (r.val U).comap (aeval η).toRingHom

@[simp] theorem test_apply (p : MvPolynomial I K) :
    r.test η p = norm u (aeval η p) := rfl

@[simp] theorem test_C (a : K) : r.test η (C a) = u a := by
  rw [test_apply, aeval_C, MvPolynomial.algebraMap_eq, norm_C]

theorem lift_test (p : (r.test η).integer) :
    ∃ f : MvPolynomial U u.integer, inc u U f = aeval η p.val :=
  lift p.property

/-- Lift the evaluated integral test to the valuation subring coefficientwise. -/
def form : (r.test η).integer →+* MvPolynomial U u.integer where
  toFun p := (r.lift_test η p).choose
  map_one' := by
    apply inc_injective
    rw [(r.lift_test η 1).choose_spec, map_one]
    exact map_one (aeval η)
  map_mul' p q := by
    apply inc_injective
    rw [(r.lift_test η _).choose_spec, map_mul, (r.lift_test η p).choose_spec,
        (r.lift_test η q).choose_spec]
    exact map_mul (aeval η) _ _
  map_zero' := by
    apply inc_injective
    rw [(r.lift_test η 0).choose_spec, map_zero]
    exact map_zero (aeval η)
  map_add' p q := by
    apply inc_injective
    rw [(r.lift_test η _).choose_spec, map_add, (r.lift_test η p).choose_spec,
        (r.lift_test η q).choose_spec]
    exact map_add (aeval η) _ _

theorem form_spec (p : (r.test η).integer) : inc u U (r.form η p) = aeval η p.val :=
  (r.lift_test η p).choose_spec

def residue : (r.test η).integer →+* MvPolynomial U k :=
  (MvPolynomial.map r.red).comp (r.form η)

/-- The result for any valid integral lift is independent of its construction. -/
theorem residue_spec (p : (r.test η).integer) (f : MvPolynomial U u.integer)
    (hf : inc u U f = aeval η p.val) : r.residue η p = map r.red f := by
  have he := inc_injective ((r.form_spec η p).trans hf.symm)
  rw [residue, RingHom.comp_apply, he]

theorem residue_unit (p : (r.test η).integer) :
    r.residue η p ≠ 0 ↔ r.test η p = 1 := by
  rw [residue, RingHom.comp_apply, red_nonzero, test_apply, ← form_spec]
  rfl

theorem residue_C (a : u.integer) (p : (r.test η).integer) (he : p.val = C (a.val)) :
    r.residue η p = C (r.red a) := by
  rw [r.residue_spec η p (C a) (by rw [he, aeval_C, MvPolynomial.algebraMap_eq]; exact map_C _ _),
    map_C]

def comparison : Weighted.Transfer.Reduction u (r.test η) k (MvPolynomial U k) where
  scalar := algebraMap K (MvPolynomial I K)
  isometry := r.test_C η
  small := r.red
  big := r.residue η
  small_unit := r.unit
  big_unit := r.residue_unit η
  compat x := r.residue_C η x _ rfl

/-- All residues, as an actual subalgebra of the ambient polynomial ring. -/
def residues : Subalgebra k (MvPolynomial U k) where
  __ := (r.residue η).range
  algebraMap_mem' a := by
    obtain ⟨b,rfl⟩ := r.onto a
    have hb : C b.val ∈ (r.test η).integer := by
      rw [Valuation.mem_integer_iff, test_C]
      exact b.property
    exact ⟨⟨_,hb⟩,r.residue_C η b _ rfl⟩

theorem mem_residues_iff {z : MvPolynomial U k} :
    z ∈ r.residues η ↔ ∃ p, r.residue η p = z := Iff.rfl

theorem residue_mem (p : (r.test η).integer) : r.residue η p ∈ r.residues η :=
  ⟨p,rfl⟩

/-- Independent residues lift to independent polynomials in the formal
test variables. -/
theorem lift_basis {J : Type} {z : J → MvPolynomial U k} (h : ∀ i, z i ∈ r.residues η)
    (hi : AlgebraicIndependent k z) :
    ∃ p : J → (r.test η).integer, (∀ i, r.residue η (p i) = z i) ∧
        AlgebraicIndependent K (fun i ↦ (p i).val) := by
  choose p hp using fun i ↦ (r.mem_residues_iff η).mp (h i)
  refine ⟨p,hp,(r.comparison η).lift_independent rfl ?_⟩
  rw [show (r.comparison η).big ∘ p = z from funext hp]
  exact hi

/-- Upper bound for the residue algebra in the projection lemma. -/
theorem residue_le : trdeg k (r.residues η) ≤ Cardinal.mk I := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis k (r.residues η)
  let z := (r.residues η).val ∘ (Subtype.val : s → r.residues η)
  have hi : AlgebraicIndependent k z :=
    hs.1.map' (f := (r.residues η).val) (fun _ _ h ↦ Subtype.ext h)
  obtain ⟨p,_,hp⟩ := r.lift_basis η (fun i ↦ i.val.property) hi
  rw [← hs.cardinalMk_eq_trdeg]
  simpa only [trdeg_of_isDomain, Cardinal.lift_id] using hp.cardinalMk_le_trdeg

end Data
end Weighted.Gauss

end

/-!
# Integral substitutions and complete preservation of values

We apply the coefficientwise Gauss valuation to actual polynomials. A
tuple δ over the valuation ring represents a specialization. Its reduction
is a substitution between the residue polynomial rings.
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial Algebra

variable {K Γ k U V I : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} (r : Data u k) (η : I → MvPolynomial U K)
    (δ : U → MvPolynomial V u.integer)

/-- Extension of an integral coordinate substitution to the ambient field. -/
def sub (δ : U → MvPolynomial V u.integer) : MvPolynomial U K →ₐ[K] MvPolynomial V K :=
  aeval (inc u V ∘ δ)

def Data.specialize (r : Data u k) (δ : U → MvPolynomial V u.integer) :
    MvPolynomial U k →ₐ[k] MvPolynomial V k :=
  aeval (map r.red ∘ δ)

@[simp] theorem sub_C (c : K) : sub δ (C c) = C c := (sub δ).commutes c

theorem sub_form (p : MvPolynomial U u.integer) :
    sub δ (inc u U p) = inc u V ((bind₁ δ) p) :=
  (map_bind₁ u.integer.subtype δ p).symm

theorem sub_le (p : MvPolynomial U K) : norm u (sub δ p) ≤ norm u p := by
  by_cases hp : p = 0
  · simp [hp]
  obtain ⟨c,hc,he⟩ := normalized u hp
  obtain ⟨P,hP⟩ := lift he.le
  apply (mul_le_mul_iff_of_pos_left (u.pos_iff.mpr hc)).mp
  rw [← norm_C_mul, ← norm_C_mul, he]
  have h : C c * sub δ p = inc u V (bind₁ δ P) := by
    rw [← sub_form, show inc u U P = C c * p from hP, map_mul, sub_C]
  rw [h]
  exact integral _

theorem Data.unit_specialize (p : (r.test η).integer) :
    r.specialize δ (r.residue η p) ≠ 0 ↔ norm u (sub δ (aeval η p.val)) = 1 := by
  rw [← form_spec, sub_form, residue, RingHom.comp_apply]
  have e := map_bind₁ r.red δ (r.form η p)
  change bind₁ (fun i ↦ map r.red (δ i)) (map r.red (r.form η p)) ≠ 0 ↔ _
  rw [← e, red_nonzero]
  rfl

/-- Injectivity on the entire residue algebra preserves every test norm. -/
theorem Data.norm_preserved
    (hinj : Function.Injective ((r.specialize δ).comp (r.residues η).val))
    (f : MvPolynomial I K) : norm u (sub δ (aeval η f)) = norm u (aeval η f) := by
  by_cases hf : aeval η f = 0
  · rw [hf,map_zero,norm_zero,norm_zero]
  obtain ⟨c,hc,he⟩ := normalized u hf
  have hform : aeval η (C c * f) = C c * aeval η f := by
    rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq]
  have h : r.test η (C c * f) = 1 := by rw [test_apply,hform,he]
  let p : (r.test η).integer := ⟨_, h.le⟩
  have hn : r.residue η p ≠ 0 := (r.residue_unit η p).mpr h
  let z : r.residues η := ⟨_,r.residue_mem η p⟩
  have hz : r.specialize δ (r.residue η p) ≠ 0 := by
    have hne : z ≠ 0 := fun heq ↦ hn (congrArg Subtype.val heq)
    exact (map_ne_zero_iff _ hinj).mpr hne
  have hu := (r.unit_specialize η δ p).mp hz
  change norm u (sub δ (aeval η (C c * f))) = 1 at hu
  rw [hform, map_mul, sub_C] at hu
  apply mul_left_cancel₀ (u.pos_iff.mpr hc).ne'
  rw [← norm_C_mul, ← norm_C_mul, hu, he]

end Weighted.Gauss

end

/-!
# Freezing all but a bounded number of coordinates

This is the simultaneous open-set assertion for the Gauss values of all
polynomial tests. The second assertion permits restoring any designated
coordinates as free variables, in particular all the noise coordinates.
-/

noncomputable section

namespace Weighted.Gauss

open MvPolynomial Algebra

variable {K Γ k U I : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} (r : Data u k) (η : I → MvPolynomial U K)
    (v : Set U) (x : v → u.integer)

def freeze (v : Set U) (x : v → u.integer) : U → MvPolynomial (↥vᶜ) u.integer := by
  classical
  exact fun j ↦ if h : j ∈ v then C (x ⟨j,h⟩) else X (⟨j,h⟩ : ↥vᶜ)

def partialFreeze (v : Set U) (x : v → u.integer) (w : Set U) :
    U → MvPolynomial U u.integer := by
  classical
  exact fun j ↦ if h : j ∈ v ∧ j ∈ w then C (x ⟨j,h.1⟩) else X j

theorem Data.specialize_freeze :
    r.specialize (freeze v x) = Weighted.Chart.project v (r.red ∘ x) := by
  classical
  apply algHom_ext
  intro j
  by_cases h : j ∈ v
  · rw [Weighted.Chart.project_fixed v (r.red ∘ x) ⟨j,h⟩]
    simp [specialize,freeze,h]
  · rw [Weighted.Chart.project_free v (r.red ∘ x) ⟨j,h⟩]
    simp [specialize,freeze,h]

theorem freeze_partial (w : Set U) :
    (sub (freeze v x)).comp (sub (partialFreeze v x w)) = sub (freeze v x) := by
  classical
  apply algHom_ext
  intro j
  by_cases h : j ∈ v ∧ j ∈ w
  · simp [sub,partialFreeze,h,freeze,inc]
  · simp [sub,partialFreeze,h,inc]

theorem freeze_le (w : Set U) (p : MvPolynomial U K) :
    norm u (sub (freeze v x) p) ≤ norm u (sub (partialFreeze v x w) p) := by
  have h := sub_le (freeze v x) (sub (partialFreeze v x w) p)
  rw [← AlgHom.comp_apply,freeze_partial] at h
  exact h

theorem Data.sparse_open [Finite U] :
    ∃ v : Set U, Cardinal.mk (↥vᶜ) ≤ Cardinal.mk I ∧
      ∃ a : MvPolynomial v k, a ≠ 0 ∧ ∀ x : v → u.integer, aeval (r.red ∘ x) a ≠ 0 →
        ∀ w : Set U, ∀ f : MvPolynomial I K,
        norm u (sub (partialFreeze v x w) (aeval η f)) = norm u (aeval η f) := by
  obtain ⟨v,hv,a,ha,ho⟩ := Weighted.Chart.sparse_open (r.residues η)
  refine ⟨v,hv.ge.trans (r.residue_le η),a,ha,fun x hx w f ↦ ?_⟩
  have hi := ho (r.red ∘ x) hx
  rw [← r.specialize_freeze] at hi
  exact le_antisymm (sub_le _ _) ((r.norm_preserved η _ hi f).ge.trans (freeze_le v x w _))

end Weighted.Gauss

end
