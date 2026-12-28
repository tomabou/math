import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The complementary cube, with polynomial dependence on the displacement

The variable set is an arbitrary finite type σ. The scalar field can be finite
and of arbitrary characteristic. No appeal to pointwise equality on the ground
field is made. The two possible values in each slot are independent
indeterminates in a polynomial ring.

The argument is inspired by the complementary evaluation idea in the supplied
binary-variation/generic-support.md. This is an independent formalization.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube

open MvPolynomial

section Pairing

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Nonzero diagonal and zero off-diagonal pairings force independent rows. -/
theorem card_le_of_pairing {K : Type*} [Field K] (a b : I → J → K)
    (diag : ∀ i, (∑ j, a i j * b i j) ≠ 0)
    (off : ∀ i k, i ≠ k → (∑ j, a i j * b k j) = 0) :
    Fintype.card I ≤ Fintype.card J := by
  classical
  have hi : LinearIndependent K a := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have coord (j : J) : (∑ k, c k * a k j) = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        using congrFun hc j
    have hz : c i * (∑ j, a i j * b i j) = 0 := by
      calc
        _ = ∑ k, c k * (∑ j, a k j * b i j) := by
          symm
          apply Fintype.sum_eq_single i
          intro k hki
          rw [off k i hki, mul_zero]
        _ = ∑ j, (∑ k, c k * a k j) * b i j := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
        _ = 0 := by simp [coord]
    exact (mul_eq_zero.mp hz).resolve_right (diag i)
  exact (Pi.basisFun K J).card_le_card_of_linearIndependent hi

/-- The same bound over a domain, by embedding in its fraction field. -/
theorem card_le_of_domain_pairing {R : Type*} [CommRing R] [IsDomain R]
    (a b : I → J → R)
    (diag : ∀ i, (∑ j, a i j * b i j) ≠ 0)
    (off : ∀ i k, i ≠ k → (∑ j, a i j * b k j) = 0) :
    Fintype.card I ≤ Fintype.card J := by
  let φ := algebraMap R (FractionRing R)
  have hφ : Function.Injective φ := IsFractionRing.injective R (FractionRing R)
  apply card_le_of_pairing (fun i j => φ (a i j)) (fun k j => φ (b k j))
  · intro i
    simpa only [map_sum, map_mul, map_zero] using hφ.ne (diag i)
  · intro i k h
    simpa only [map_sum, map_mul, map_zero] using congrArg φ (off i k h)

end Pairing

section Projection

variable {σ R S : Type*} [CommRing R] [CommRing S]

/-- Kernel of the projection retaining the coefficients missing at least one slot. -/
def ProperZero (p : MvPolynomial σ R) : Prop :=
  ∀ d : σ →₀ ℕ, (∃ i, d i = 0) → coeff d p = 0

/-- Translation of the arguments by the vector r. -/
def shift (r : σ → R) : MvPolynomial σ R →+* MvPolynomial σ R :=
  eval₂Hom C (fun i => X i + C (r i))

@[simp] theorem shift_C (r : σ → R) (x : R) :
    shift r (C x) = C x := eval₂Hom_C _ _ _

/-- A polynomial with only full-support coefficients vanishes on each face.
The coefficient ring may be mapped to a different target ring. -/
theorem eval_zero_of_properZero [Fintype σ] (φ : R →+* S)
    (w : σ → S) {p : MvPolynomial σ R} (hp : ProperZero p)
    (i : σ) (hi : w i = 0) : eval₂Hom φ w p = 0 := by
  classical
  change eval₂ φ w p = 0
  rw [eval₂_eq']
  apply Finset.sum_eq_zero
  intro d _
  by_cases hd : d i = 0
  · rw [hp d ⟨i, hd⟩, map_zero, zero_mul]
  · have hz : (∏ j, w j ^ d j) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [hi, zero_pow hd]
    rw [hz, mul_zero]

/-- After a translation the vanishing faces move to the translated center. -/
theorem eval_zero_of_shift [Fintype σ] (r : σ → R) (φ : R →+* S)
    (w : σ → S) {p : MvPolynomial σ R} (hp : ProperZero (shift r p))
    (i : σ) (hi : w i = φ (r i)) : eval₂Hom φ w p = 0 := by
  let v : σ → S := fun j => w j - φ (r j)
  have h : (eval₂Hom φ v).comp (shift r) = eval₂Hom φ w := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [shift, RingHom.comp_apply, eval₂Hom_C]
    · intro j
      simp only [shift, RingHom.comp_apply, eval₂Hom_X', map_add, eval₂Hom_C,
        v, sub_add_cancel]
  rw [← h, RingHom.comp_apply]
  exact eval_zero_of_properZero φ v hp i (sub_eq_zero.mpr hi)

end Projection

section Indeterminates

variable {σ K : Type*} [CommRing K]

/-- One variable per displacement coordinate. -/
abbrev Params (σ K : Type*) [CommRing K] := MvPolynomial σ K

/-- Two independent choices in every coordinate. -/
abbrev Grid (σ K : Type*) [CommRing K] := MvPolynomial (σ × Bool) K

/-- A polynomial in y whose coefficients are polynomials in the center r. -/
abbrev Family (σ K : Type*) [CommRing K] := MvPolynomial σ (Params σ K)

def atVertex (b : σ → Bool) : Params σ K →+* Grid σ K :=
  eval₂Hom C (fun i => X (i, b i))

/-- Coefficients use r. The arguments use the complementary vertex of s. -/
def corner (r s : σ → Bool) : Family σ K →+* Grid σ K :=
  eval₂Hom (atVertex r) (fun i => X (i, !(s i)))

/-- A diagonal corner merely renames two independent variable families. -/
def unpack (r : σ → Bool) : Grid σ K →+* Family σ K :=
  eval₂Hom (C.comp C) (fun ib =>
    if ib.2 = r ib.1 then C (X ib.1) else X ib.1)

theorem corner_injective (r : σ → Bool) :
    Function.Injective (corner (K := K) r r) := by
  have hl : (unpack (K := K) r).comp (atVertex r) = C := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, atVertex, unpack, eval₂Hom_C]
    · intro i
      simp only [RingHom.comp_apply, atVertex, unpack, eval₂Hom_X', if_true]
  have h : (unpack (K := K) r).comp (corner r r) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simp only [RingHom.comp_apply, corner, eval₂Hom_C, RingHom.id_apply]
      exact DFunLike.congr_fun hl p
    · intro i
      simp only [RingHom.comp_apply, corner, unpack, eval₂Hom_X', RingHom.id_apply]
      cases r i <;> rfl
  have hi : Function.LeftInverse (unpack (K := K) r) (corner r r) :=
    fun p => DFunLike.congr_fun h p
  exact hi.injective

private theorem flip_of_ne {x y : Bool} (h : x ≠ y) : (!y) = x := by
  cases x <;> cases y <;> simp_all

/-- Off-diagonal corners identify at least one coefficient variable with
the argument in the same slot. -/
theorem corner_zero [Fintype σ] {r s : σ → Bool} (hrs : r ≠ s)
    {p : Family σ K} (hp : ProperZero (shift X p)) :
    corner r s p = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hrs
  apply eval_zero_of_shift X (atVertex r) (fun j => X (j, !(s j))) hp i
  simp only [atVertex, eval₂Hom_X', flip_of_ne hi]

theorem corner_C (r s : σ → Bool) (p : Params σ K) :
    corner r s (C p) = atVertex r p :=
  eval₂Hom_C _ _ _

theorem corner_base (r s : σ → Bool) (p : Params σ K) :
    corner r s (MvPolynomial.map C p) = atVertex (fun i => !(s i)) p := by
  have h : (atVertex (K := K) r).comp C = C := by
    ext a
    simp only [RingHom.comp_apply, atVertex, eval₂Hom_C]
  unfold corner
  rw [eval₂Hom_map_hom, h]
  rfl

end Indeterminates

section PolynomialCube

variable {σ K J : Type*} [CommRing K] [IsDomain K] [Fintype J]

/-- A combination of the base polynomials with coefficients in the
polynomial ring of the generic displacement. -/
def polynomialCombination (p a : J → Params σ K) : Family σ K :=
  ∑ j, C (a j) * MvPolynomial.map C (p j)

/-- A nonzero full-support kernel element forces at least as many generators
as vertices of the Boolean cube. There is no assumption that the listed
generators are independent. -/
theorem cube_lower_bound [Fintype σ] (p a : J → Params σ K)
    (hne : polynomialCombination p a ≠ 0)
    (hp : ProperZero (shift X (polynomialCombination p a))) :
    2 ^ Fintype.card σ ≤ Fintype.card J := by
  classical
  let u : (σ → Bool) → J → Grid σ K := fun r j => atVertex r (a j)
  let v : (σ → Bool) → J → Grid σ K :=
    fun s j => atVertex (fun i => !(s i)) (p j)
  have pair (r s : σ → Bool) :
      (∑ j, u r j * v s j) = corner r s (polynomialCombination p a) := by
    simp only [polynomialCombination, map_sum, map_mul, corner_C, corner_base, u, v]
  have diag (r : σ → Bool) : (∑ j, u r j * v r j) ≠ 0 := by
    rw [pair]
    exact fun h => hne ((corner_injective r) (h.trans (map_zero _).symm))
  have off (r s : σ → Bool) (h : r ≠ s) : (∑ j, u r j * v s j) = 0 := by
    rw [pair]
    exact corner_zero h hp
  have hcard := card_le_of_domain_pairing u v diag off
  simpa only [Fintype.card_fun, Fintype.card_bool] using hcard

theorem polynomial_cube [Fintype σ] (p a : J → Params σ K)
    (hsize : Fintype.card J < 2 ^ Fintype.card σ)
    (hp : ProperZero (shift X (polynomialCombination p a))) :
    polynomialCombination p a = 0 := by
  by_contra hne
  exact hsize.not_ge (cube_lower_bound p a hne hp)

end PolynomialCube

section Clearing

variable {F J : Type*} [Field F]
    [Fintype J]

/-- One common denominator for finitely many fraction-field coefficients. -/
theorem common_denominator (R : Type*) [CommRing R] [IsDomain R]
    [Algebra R F] [IsFractionRing R F] (c : J → F) :
    ∃ (d : R) (a : J → R), d ≠ 0 ∧
      ∀ j, algebraMap R F (a j) = algebraMap R F d * c j := by
  classical
  choose n d hd he using fun j => IsFractionRing.div_surjective (A := R) (c j)
  have hd0 (j : J) : d j ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (hd j)
  let D := ∏ j, d j
  let D' : J → R := fun i => ∏ j ∈ Finset.univ.erase i, d j
  refine ⟨D, fun j => D' j * n j, Finset.prod_ne_zero_iff.mpr (fun j _ => hd0 j), ?_⟩
  intro j
  have hdj : algebraMap R F (d j) ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective R F).ne (hd0 j)
  have hmul : algebraMap R F (n j) = algebraMap R F (d j) * c j := by
    rw [mul_comm]
    exact (div_eq_iff hdj).mp (he j)
  have hprod : D' j * d j = D := Finset.prod_erase_mul _ _ (Finset.mem_univ j)
  rw [map_mul, hmul, ← mul_assoc, ← map_mul, hprod]

end Clearing

section ScalarChange

variable {σ R S : Type*} [CommRing R] [CommRing S]

/-- Translation commutes with extension of coefficients. -/
theorem map_shift (φ : R →+* S) (r : σ → R) (p : MvPolynomial σ R) :
    MvPolynomial.map φ (shift r p) = shift (φ ∘ r) (MvPolynomial.map φ p) := by
  have h : (MvPolynomial.map φ).comp (shift r) =
      (shift (φ ∘ r)).comp (MvPolynomial.map φ) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply, shift, eval₂Hom_C, map_C]
    · intro i
      simp only [RingHom.comp_apply, shift, eval₂Hom_X', map_X, map_add, map_C,
        Function.comp_apply]
  exact DFunLike.congr_fun h p

theorem ProperZero.of_map {φ : R →+* S} (hφ : Function.Injective φ)
    {p : MvPolynomial σ R} (h : ProperZero (MvPolynomial.map φ p)) :
    ProperZero p := by
  intro d hd
  apply hφ
  rw [map_zero, ← coeff_map]
  exact h d hd

theorem ProperZero.C_mul {p : MvPolynomial σ R} (hp : ProperZero p)
    (a : R) : ProperZero (C a * p) := by
  intro d hd
  rw [coeff_C_mul, hp d hd, mul_zero]

end ScalarChange

section GenericCube

variable {σ K J F : Type*} [Field K] [Fintype J] [Field F]
    [Algebra (Params σ K) F] [IsFractionRing (Params σ K) F]

/-- The coefficients of the base polynomials embedded in the displacement field. -/
def baseMap (σ K F : Type*) [Field K] [Field F]
    [Algebra (Params σ K) F] : K →+* F :=
  (algebraMap (Params σ K) F).comp C

/-- Independent formal displacements, one for each variable. -/
def generic (σ K F : Type*) [Field K] [Field F]
    [Algebra (Params σ K) F] : σ → F :=
  algebraMap (Params σ K) F ∘ X

/-- Exact generic translation lemma in a fraction field, for any finite
family of generators. No infinite-field hypothesis. -/
theorem generic_cube_combination [Fintype σ] (p : J → Params σ K)
    (hsize : Fintype.card J < 2 ^ Fintype.card σ)
    (c : J → F)
    (hp : ProperZero (shift (generic σ K F)
      (∑ j, C (c j) * MvPolynomial.map (baseMap σ K F) (p j)))) :
    (∑ j, C (c j) * MvPolynomial.map (baseMap σ K F) (p j)) = 0 := by
  let φ := algebraMap (Params σ K) F
  have inj : Function.Injective φ := IsFractionRing.injective _ _
  obtain ⟨d, a, hd, ha⟩ := common_denominator (Params σ K) c
  let Q := ∑ j, C (c j) * MvPolynomial.map (baseMap σ K F) (p j)
  have he : MvPolynomial.map φ (polynomialCombination p a) = C (φ d) * Q := by
    simp only [polynomialCombination, map_sum, map_mul, map_C, map_map, baseMap,
      Q, φ, ha, Finset.mul_sum, mul_assoc]
  have hprop : ProperZero (shift X (polynomialCombination p a)) := by
    apply ProperZero.of_map inj
    rw [map_shift, he, map_mul, shift_C]
    change ProperZero (C (φ d) * shift (generic σ K F) Q)
    exact hp.C_mul _
  have hzero := polynomial_cube p a hsize hprop
  rw [hzero, map_zero] at he
  have hdφ : φ d ≠ 0 := by simpa only [map_zero] using inj.ne hd
  have hdC : (C (φ d) : MvPolynomial σ F) ≠ 0 := by
    simpa only [map_zero] using (C_injective (σ := σ) (R := F)).ne hdφ
  exact (mul_eq_zero.mp he.symm).resolve_left hdC

/-- Kernel version for the scalar-extended span. -/
theorem generic_cube_span [Fintype σ] (p : J → Params σ K)
    (hsize : Fintype.card J < 2 ^ Fintype.card σ) {q : MvPolynomial σ F}
    (hq : q ∈ Submodule.span F (Set.range fun j =>
      MvPolynomial.map (baseMap σ K F) (p j)))
    (hp : ProperZero (shift (generic σ K F) q)) : q = 0 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hq
  simp_rw [MvPolynomial.smul_eq_C_mul] at hc
  rw [← hc] at hp ⊢
  exact generic_cube_combination p hsize c hp

end GenericCube

end WeightedCube

end

/-!
# The exact threshold in the complementary cube lemma

The lower bound is stated for a finite-dimensional subspace, then
matched by the squarefree space. All scalar fields are allowed.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube

open MvPolynomial

section Subspaces

variable {σ K F : Type*} [Field K] [Field F]
    [Algebra (Params σ K) F] [IsFractionRing (Params σ K) F]

/-- The span over the rational function field of the image of a subspace. -/
def extendSpace (F : Type*) [Field F] [Algebra (Params σ K) F]
    (V : Submodule K (MvPolynomial σ K)) : Submodule F (MvPolynomial σ F) :=
  Submodule.span F (MvPolynomial.map (baseMap σ K F) '' (V : Set (MvPolynomial σ K)))

/-- The displacement is generic over the original scalar field. If fewer
than 2^h dimensions are available, no nonzero element of the extended
space can lose every proper coefficient after translation. -/
theorem generic_cube_subspace [Fintype σ] (V : Submodule K (MvPolynomial σ K))
    [Module.Finite K V] (hsize : Module.finrank K V < 2 ^ Fintype.card σ)
    {q : MvPolynomial σ F} (hq : q ∈ extendSpace F V)
    (hp : ProperZero (shift (generic σ K F) q)) : q = 0 := by
  classical
  let b := Module.finBasis K V
  let p : Fin (Module.finrank K V) → MvPolynomial σ K := fun j => (b j).1
  let W := Submodule.span F (Set.range fun j =>
      MvPolynomial.map (baseMap σ K F) (p j))
  have hw : extendSpace F V ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    let y : V := ⟨x,hx⟩
    have hsum : (∑ j, b.repr y j • p j) = x := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply, p, y]
        using congrArg V.subtype (b.sum_repr y)
    rw [← hsum, map_sum]
    apply W.sum_mem
    intro i _
    rw [MvPolynomial.smul_eq_C_mul, map_mul, map_C, MvPolynomial.C_mul']
    exact W.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  exact generic_cube_span p (by simpa using hsize) (hw hq) hp

end Subspaces

section Sharp

end Sharp

end WeightedCube

end

/-!
# From local linear equations to the two projection tests

This file connects the complementary cube to its two uses in the weighted proof.
The first test comes from a nonzero linear equation on each set of ℓ coordinates.
The second test uses a matrix with ordinary columns and noise columns. A row
combination lies in the noise-free subspace precisely when all noise entries vanish.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube

open MvPolynomial

section LocalEquations

variable {σ K : Type*} [Field K]

/-- For every ℓ distinct coefficient positions there is a nontrivial linear
relation on that list. Positions known to vanish may use a unit relation. -/
def RowRelations (V : Submodule K (MvPolynomial σ K)) (ℓ : ℕ) : Prop :=
  ∀ t : Fin ℓ ↪ (σ →₀ ℕ), ∃ c : Fin ℓ → K, (∃ j, c j ≠ 0) ∧
    ∀ p ∈ V, (∑ j, c j * coeff (t j) p) = 0

/-- It suffices to impose the condition inside a prescribed monomial set. -/
theorem rowRelations_of_support {V : Submodule K (MvPolynomial σ K)} {ℓ : ℕ}
    (D : Set (σ →₀ ℕ))
    (hsupp : ∀ p ∈ V, ∀ d ∉ D, coeff d p = 0)
    (h : ∀ t : Fin ℓ ↪ (σ →₀ ℕ), (∀ j, t j ∈ D) →
      ∃ c : Fin ℓ → K, (∃ j, c j ≠ 0) ∧
        ∀ p ∈ V, (∑ j, c j * coeff (t j) p) = 0) :
    RowRelations V ℓ := by
  classical
  intro t
  by_cases ht : ∀ j, t j ∈ D
  · exact h t ht
  obtain ⟨i, hi⟩ := not_forall.mp ht
  refine ⟨fun j => if j = i then 1 else 0, ⟨i, by simp⟩, ?_⟩
  intro p hp
  simp [ite_mul, hsupp p hp _ hi]

/-- A maximal independent family of coefficient functionals still separates
the vectors of V. No prior finite-dimensionality assumption is needed. -/
theorem kernel_bound {V : Submodule K (MvPolynomial σ K)} {ℓ : ℕ}
    (hrel : RowRelations V ℓ) : Module.Finite K V ∧ Module.finrank K V < ℓ := by
  classical
  let u : (σ →₀ ℕ) → (V →ₗ[K] K) := fun d => (MvPolynomial.lcoeff K d).comp V.subtype
  obtain ⟨T, a, ha, hsp, hli⟩ := exists_linearIndependent' K u
  have hno : ¬Nonempty (Fin ℓ ↪ T) := by
    rintro ⟨e⟩
    let t : Fin ℓ ↪ (σ →₀ ℕ) := e.trans ⟨a,ha⟩
    obtain ⟨c, ⟨j,hj⟩,hc⟩ := hrel t
    have hz : (∑ i, c i • (u ∘ a) (e i)) = 0 := by
      apply LinearMap.ext
      intro p
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply]
      exact hc p.1 p.2
    exact hj ((Fintype.linearIndependent_iff.mp (hli.comp e e.injective)) c hz j)
  haveI : Finite T := by
    by_contra h
    letI : Infinite T := ⟨h⟩
    exact hno ⟨⟨fun i => Infinite.natEmbedding T i.val,
      (Infinite.natEmbedding T).injective.comp Fin.val_injective⟩⟩
  letI := Fintype.ofFinite T
  have ht : Fintype.card T < ℓ := by
    apply Nat.lt_of_not_ge
    intro h
    exact hno (Function.Embedding.nonempty_of_card_le (by simpa using h))
  let restr : V →ₗ[K] (T → K) := LinearMap.pi (u ∘ a)
  have hinj : Function.Injective restr := by
    intro x y h
    apply Subtype.ext
    apply MvPolynomial.ext
    intro d
    have hm : u d ∈ Submodule.span K (Set.range (u ∘ a)) := by
      rw [hsp]
      exact Submodule.subset_span (Set.mem_range_self d)
    have hall : ∀ v ∈ Submodule.span K (Set.range (u ∘ a)), v x = v y := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i,rfl⟩ := hz
        exact congrFun h i
      | zero => rfl
      | add z w _ _ hz hw => simp only [LinearMap.add_apply,hz,hw]
      | smul c z _ hz => simp only [LinearMap.smul_apply,hz]
    exact hall (u d) hm
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi] at hdim
  exact ⟨Module.Finite.of_injective restr hinj, lt_of_le_of_lt hdim ht⟩

/-- Trivial kernel for the projection to coefficients missing a label. -/
def DetectsProper (V : Submodule K (MvPolynomial σ K)) : Prop :=
  ∀ p ∈ V, ProperZero p → p = 0

end LocalEquations

section Covariance

variable {σ K F : Type*} [Fintype σ] [Field K] [Field F]
    [Algebra (Params σ K) F] [IsFractionRing (Params σ K) F]

/-- The inclusion in the covariance identity needed for the cube argument. -/
def Covariant (V : Submodule K (MvPolynomial σ K))
    (W : Submodule F (MvPolynomial σ F)) : Prop :=
  ∀ p ∈ W, ∃ q ∈ extendSpace F V, p = shift (generic σ K F) q

/-- The generic translated kernel has injective proper projection. -/
theorem covariant_detects {V : Submodule K (MvPolynomial σ K)}
    [Module.Finite K V] {W : Submodule F (MvPolynomial σ F)}
    (hsize : Module.finrank K V < 2 ^ Fintype.card σ)
    (hcov : Covariant V W) : DetectsProper W := by
  intro p hp hz
  obtain ⟨q,hq,rfl⟩ := hcov p hp
  rw [generic_cube_subspace V hsize hq hz, map_zero]

/-- First application. The dimension bound is a consequence of the local
linear equations, and the generic translated projection is injective. -/
theorem local_kernel_detects {V : Submodule K (MvPolynomial σ K)}
    {W : Submodule F (MvPolynomial σ F)} {ℓ : ℕ}
    (hrel : RowRelations V ℓ) (hℓ : ℓ ≤ 2 ^ Fintype.card σ)
    (hcov : Covariant V W) : DetectsProper W := by
  obtain ⟨hf, hdim⟩ := kernel_bound hrel
  letI := hf
  exact covariant_detects (lt_of_lt_of_le hdim hℓ) hcov

end Covariance

section MatrixTest

variable {σ K J N : Type*} [Field K] [Fintype J]

/-- Each row is divided into an ordinary polynomial and a block of
coefficients containing a noise variable. -/
abbrev Row (σ K N : Type*) [Field K] := MvPolynomial σ K × (N → K)

def noiseFree (R : J → Row σ K N) : Submodule K (MvPolynomial σ K) where
  carrier := {p | (p,0) ∈ Submodule.span K (Set.range R)}
  zero_mem' := (Submodule.span K (Set.range R)).zero_mem
  add_mem' := by
    intro p q hp hq
    change (p,0) ∈ Submodule.span K (Set.range R) at hp
    change (q,0) ∈ Submodule.span K (Set.range R) at hq
    change (p+q,0) ∈ Submodule.span K (Set.range R)
    simpa using Submodule.add_mem _ hp hq
  smul_mem' := by
    intro a p hp
    change (p,0) ∈ Submodule.span K (Set.range R) at hp
    change (a • p,0) ∈ Submodule.span K (Set.range R)
    simpa using Submodule.smul_mem _ a hp

/-- All entries with noise are retained. Among the remaining entries,
retain just the monomials missing some label. -/
def retain (σ K N : Type*) [Field K] :
    Row σ K N →ₗ[K] (({d : σ →₀ ℕ // ∃ i, d i = 0} → K) × (N → K)) where
  toFun r := (fun d => coeff d.1 r.1,r.2)
  map_add' := by
    intro r s
    ext <;> simp [coeff_add]
  map_smul' := by
    intro a r
    ext <;> simp [coeff_smul]

theorem retain_zero_iff (r : Row σ K N) :
    retain σ K N r = 0 ↔ ProperZero r.1 ∧ r.2 = 0 := by
  constructor
  · intro h
    exact ⟨fun d hd => congrFun (congrArg Prod.fst h) ⟨d,hd⟩, congrArg Prod.snd h⟩
  · rintro ⟨hp, hn⟩
    exact Prod.ext (funext fun d => hp d.1 d.2) hn

/-- A projected matrix with independent original rows has full row rank
exactly when the noise-free subspace passes the proper projection test. -/
theorem matrix_test (R : J → Row σ K N) (hR : LinearIndependent K R) :
    LinearIndependent K (retain σ K N ∘ R) ↔ DetectsProper (noiseFree R) := by
  constructor
  · intro hi p hp hz
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
      (show (p,0) ∈ Submodule.span K (Set.range R) from hp)
    have h : (∑ j, c j • (retain σ K N ∘ R) j) = 0 := by
      have hr := congrArg (retain σ K N) hc
      rw [map_sum, (retain_zero_iff (p,0)).mpr ⟨hz,rfl⟩] at hr
      simp only [map_smul] at hr
      exact hr
    have hc0 := Fintype.linearIndependent_iff.mp hi c h
    have hzero : (p, (0 : N → K)) = 0 := by
      rw [← hc]
      simp [hc0]
    exact congrArg Prod.fst hzero
  · intro hi
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    let r := ∑ j, c j • R j
    have hz : retain σ K N r = 0 := by
      simpa only [r,map_sum,map_smul,Function.comp_apply] using hc
    obtain ⟨hp,hn⟩ := (retain_zero_iff r).mp hz
    have hr : r ∈ Submodule.span K (Set.range R) :=
      (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨c,rfl⟩
    have hm : r.1 ∈ noiseFree R := by
      change (r.1,0) ∈ Submodule.span K (Set.range R)
      rw [← hn]
      exact hr
    have he : r = 0 := Prod.ext (hi _ hm hp) hn
    exact Fintype.linearIndependent_iff.mp hR c he

end MatrixTest

section Transfer

end Transfer

end WeightedCube

end

/-!
# The product bound behind the second complementary cube

All arguments of a test lie in a fixed span containing 1. A polynomial
test of degree at most B then lies in the span of at most |J|^B
explicit products. There is no dependence on the number of test variables.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Product

open MvPolynomial

variable {σ J E L : Type*} [Field L]

def family (B : ℕ) (p : J → MvPolynomial σ L) (a : Fin B → J) :
    MvPolynomial σ L := ∏ i, p (a i)

def space (B : ℕ) (p : J → MvPolynomial σ L) :
    Submodule L (MvPolynomial σ L) :=
  Submodule.span L (Set.range (family B p))

variable [Fintype J] [Fintype E]

theorem dimension (B : ℕ) (p : J → MvPolynomial σ L) :
    Module.finrank L (space B p) ≤ Fintype.card J ^ B := by
  classical
  simpa only [space,Set.finrank,Fintype.card_fun,Fintype.card_fin] using
    (finrank_range_le_card (R := L) (family B p))

/-- Expand a product of linear combinations. -/
theorem product_mem {B : ℕ} (p : J → MvPolynomial σ L)
    (g : Fin B → MvPolynomial σ L)
    (hg : ∀ i, g i ∈ Submodule.span L (Set.range p)) :
    (∏ i, g i) ∈ space B p := by
  classical
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun L).mp (hg i)
  have he : (∏ i, g i) = ∑ a : Fin B → J, ∏ i, c i (a i) • p (a i) := by
    rw [← Fintype.prod_sum (fun i j => c i j • p j)]
    exact Finset.prod_congr rfl (fun i _ => (hc i).symm)
  rw [he]
  apply Submodule.sum_mem
  intro a _
  have hm : (∏ i, c i (a i) • p (a i)) =
      (∏ i, c i (a i)) • family B p a := by
    simp only [MvPolynomial.smul_eq_C_mul,Finset.prod_mul_distrib,map_prod,family]
  rw [hm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self a))

/-- Shorter products are padded with the constant polynomial 1. -/
theorem shorter_mem {B : ℕ} (p : J → MvPolynomial σ L)
    (h1 : 1 ∈ Submodule.span L (Set.range p))
    (g : E → MvPolynomial σ L) (hg : ∀ i, g i ∈ Submodule.span L (Set.range p))
    (hB : Fintype.card E ≤ B) : (∏ i, g i) ∈ space B p := by
  classical
  let T := E ⊕ Fin (B - Fintype.card E)
  have hcard : Fintype.card (Fin B) = Fintype.card T := by
    simp only [T,Fintype.card_fin,Fintype.card_sum,Nat.add_sub_of_le hB]
  let e := Fintype.equivOfCardEq hcard
  let g' : T → MvPolynomial σ L := Sum.elim g (fun _ => 1)
  have hg' : ∀ i, g' (e i) ∈ Submodule.span L (Set.range p) := by
    intro i
    cases e i with
    | inl j => exact hg j
    | inr j => exact h1
  have hm := product_mem p (fun i => g' (e i)) hg'
  rw [Equiv.prod_comp e g'] at hm
  simpa [T,g',Fintype.prod_sum_type] using hm

theorem powers_mem {B : ℕ} (p : J → MvPolynomial σ L)
    (h1 : 1 ∈ Submodule.span L (Set.range p))
    (g : E → MvPolynomial σ L) (hg : ∀ i, g i ∈ Submodule.span L (Set.range p))
    (d : E →₀ ℕ) (hd : (∑ i, d i) ≤ B) :
    (∏ i, g i ^ d i) ∈ space B p := by
  classical
  have hcard : Fintype.card (Σ i, Fin (d i)) ≤ B := by
    simpa only [Fintype.card_sigma,Fintype.card_fin] using hd
  have hm := shorter_mem p h1 (fun i : Σ i, Fin (d i) => g i.1)
    (fun i => hg i.1) hcard
  rw [Fintype.prod_sigma] at hm
  simpa using hm

/-- Evaluate an arbitrary bounded-degree polynomial in the given span. -/
theorem test_mem {B : ℕ} (p : J → MvPolynomial σ L)
    (h1 : 1 ∈ Submodule.span L (Set.range p))
    (g : E → MvPolynomial σ L) (hg : ∀ i, g i ∈ Submodule.span L (Set.range p))
    (f : MvPolynomial E L) (hd : totalDegree f ≤ B) :
    eval₂Hom C g f ∈ space B p := by
  classical
  change eval₂ C g f ∈ space B p
  rw [eval₂_eq']
  apply Submodule.sum_mem
  intro d hd'
  rw [MvPolynomial.C_mul']
  apply Submodule.smul_mem
  apply powers_mem p h1 g hg d
  have h := (le_totalDegree hd').trans hd
  rw [Finsupp.sum_fintype] at h
  · exact h
  · intro i
    rfl

end WeightedCube.Product

end

/-!
# Descent of homogeneous equations and the covariance step

The coefficient-wise extension of a kernel is its scalar-extended span.
This proof allows an arbitrary extension field and arbitrarily many
equations. Each equation itself has finitely many terms. It suffices to
check the original equations after undoing the translation.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube

open MvPolynomial

section Descent

variable {σ K F : Type*} [Field K] [Field F]

/-- Apply a scalar functional to each coefficient. -/
def projectCoeffs (l : F →+ K) (p : MvPolynomial σ F) : MvPolynomial σ K :=
  Finsupp.mapRange l (map_zero l) p

@[simp] theorem coeff_project (l : F →+ K) (p : MvPolynomial σ F) (d : σ →₀ ℕ) :
    coeff d (projectCoeffs l p) = l (coeff d p) :=
  coeff_mapRange l (map_zero l) p d

/-- Decompose all coefficients using a common finite part of a basis.
The field extension itself may have infinite degree. -/
theorem projected_mem_span (φ : K →+* F) (V : Submodule K (MvPolynomial σ K))
    (q : MvPolynomial σ F)
    (h : ∀ l : F →+ K, (∀ c x, l (φ c * x) = c * l x) → projectCoeffs l q ∈ V) :
    q ∈ Submodule.span F (MvPolynomial.map φ '' (V : Set (MvPolynomial σ K))) := by
  classical
  letI : Algebra K F := φ.toAlgebra
  let b := Module.Free.chooseBasis K F
  let T := q.support.biUnion (fun d => (b.repr (coeff d q)).support)
  let proj := fun i => (b.coord i).toAddMonoidHom
  have hp (i) : projectCoeffs (proj i) q ∈ V := by
    apply h
    intro c x
    change b.coord i (algebraMap K F c * x) = c * b.coord i x
    rw [← Algebra.smul_def,map_smul,smul_eq_mul]
  have he : (∑ i ∈ T, b i • MvPolynomial.map φ (projectCoeffs (proj i) q)) = q := by
    ext d
    rw [coeff_sum]
    have hs : (b.repr (coeff d q)).support ⊆ T := by
      intro i hi
      by_cases hd : d ∈ q.support
      · exact Finset.mem_biUnion.mpr ⟨d,hd,hi⟩
      · have hz := not_ne_iff.mp (mt mem_support_iff.mpr hd)
        simp [hz] at hi
    have hb := b.linearCombination_repr (coeff d q)
    rw [Finsupp.linearCombination_apply,Finsupp.sum] at hb
    have hT : (∑ i ∈ T, b.repr (coeff d q) i • b i) = coeff d q := by
      rw [← Finset.sum_subset hs]
      · exact hb
      · intro i _ hi
        rw [Finsupp.notMem_support_iff.mp hi,zero_smul]
    apply Eq.trans _ hT
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_smul,coeff_map,coeff_project,smul_eq_mul,mul_comm,Algebra.smul_def]
    rfl
  rw [← he]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    (Set.mem_image_of_mem _ (hp i)))

end Descent

section Translation

variable {σ K : Type*} [CommRing K]

theorem shift_add (r s : σ → K) (p : MvPolynomial σ K) :
    shift r (shift s p) = shift (r+s) p := by
  have h : (shift r).comp (shift s) = shift (r+s) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      simp only [RingHom.comp_apply,shift,eval₂Hom_X',map_add,eval₂Hom_C,
        Pi.add_apply,add_assoc]
  exact DFunLike.congr_fun h p

theorem shift_zero (p : MvPolynomial σ K) : shift 0 p = p := by
  have h : shift (0 : σ → K) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      simp [shift]
  exact DFunLike.congr_fun h p

theorem shift_undo (r : σ → K) (p : MvPolynomial σ K) :
    shift r (shift (-r) p) = p := by rw [shift_add,add_neg_cancel,shift_zero]

end Translation

section Covariant

end Covariant

end WeightedCube

end
