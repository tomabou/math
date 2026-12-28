import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import WeightedEdmonds.Cube.Linear

/-!
# Normalization and retained minors over a valuation ring

We use the defining divisibility test for an additive valuation. For a
valuation ring O with inclusion ι into its field L we have ν(x) ≤ ν(y)
exactly when y = x ι(a) for some a : O, including x = y = 0.
The residue map π kills exactly the nonunits. The normalization statements
hold under just these properties, so the value group need not be discrete.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Minor

section Rank

variable {J I K : Type*} [Fintype J] [DecidableEq J]

/-- Ordered choice of columns, allowing repeated columns (zero minor). -/
def cols (M : Matrix J I K) (p : J → I) : Matrix J J K := M.submatrix id p

theorem independent_of_minor [Field K] (M : Matrix J I K) (p : J → I)
    (hp : (cols M p).det ≠ 0) : LinearIndependent K M.row := by
  have hi := Matrix.linearIndependent_rows_of_det_ne_zero hp
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply Fintype.linearIndependent_iff.mp hi c
  funext j
  have hh := congrFun hc (p j)
  simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,cols,
    Matrix.submatrix_apply,Matrix.row,id_eq] using hh

/-- Full row rank is certified by one nonzero square minor. -/
theorem independent_iff_minor [Field K] [Fintype I] (M : Matrix J I K) :
    LinearIndependent K M.row ↔ ∃ p : J → I, (cols M p).det ≠ 0 := by
  classical
  constructor
  · intro h
    obtain ⟨T,a,ha,hsp,hli⟩ := exists_linearIndependent' K M.col
    haveI : Finite T := Finite.of_injective a ha
    letI := Fintype.ofFinite T
    have hrow : LinearIndependent K (M.submatrix id a).row := by
      apply Fintype.linearIndependent_iff.mpr
      intro c hc
      have hzero (y : J → K) (hy : y ∈ Submodule.span K (Set.range (M.col ∘ a))) :
          (∑ j, c j * y j) = 0 := by
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨t,rfl⟩ := hy
          simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
            Matrix.row,Matrix.col,Matrix.transpose_apply,Matrix.submatrix_apply,
            Function.comp_apply,id_eq] using congrFun hc t
        | zero => simp
        | add y z _ _ hy hz =>
          simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hy,hz,add_zero]
        | smul x y _ hy =>
          simp only [Pi.smul_apply,smul_eq_mul]
          simp_rw [mul_left_comm _ x,← Finset.mul_sum,hy,mul_zero]
      apply Fintype.linearIndependent_iff.mp h c
      funext i
      have hi : M.col i ∈ Submodule.span K (Set.range (M.col ∘ a)) := by
        rw [hsp]
        exact Submodule.subset_span (Set.mem_range_self _)
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
        Matrix.row,Matrix.col,Matrix.transpose_apply] using hzero _ hi
    have heq : Fintype.card J = Fintype.card T :=
      le_antisymm ((Pi.basisFun K T).card_le_card_of_linearIndependent hrow)
        ((Pi.basisFun K J).card_le_card_of_linearIndependent hli)
    let e := Fintype.equivOfCardEq heq
    refine ⟨a ∘ e,?_⟩
    have hc : LinearIndependent K (cols M (a ∘ e)).col := hli.comp e e.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_cols_iff_isUnit.mp hc)).ne_zero
  · rintro ⟨p,hp⟩
    exact independent_of_minor M p hp

end Rank

section Valuation

variable {J I L O K Γ : Type*} [Fintype J] [DecidableEq J]
    [Field L] [CommRing O] [Field K] [LinearOrder Γ]

/-- The valuation comparisons used in this proof. -/
def Compares (ι : O →+* L) (ν : L → Γ) : Prop :=
  ∀ x y, ν x ≤ ν y ↔ ∃ a : O, y = x * ι a

/-- A determinant of least valuation. -/
def Optimal (ν : L → Γ) (M : Matrix J I L) (p : J → I) : Prop :=
  ∀ q : J → I, ν (cols M p).det ≤ ν (cols M q).det

theorem exists_optimal [Fintype I] (ν : L → Γ) (M : Matrix J I L)
    (hM : LinearIndependent L M.row) : ∃ p, Optimal ν M p := by
  classical
  obtain ⟨p,_⟩ := (independent_iff_minor M).mp hM
  obtain ⟨q,_,hq⟩ := Finset.exists_min_image Finset.univ (fun r => ν (cols M r).det)
    ⟨p,Finset.mem_univ p⟩
  exact ⟨q,fun r => hq r (Finset.mem_univ r)⟩

/-- N is an integral representative of the rows normalized at a minor p. -/
def Normalized (ι : O →+* L) (M : Matrix J I L) (p : J → I)
    (N : Matrix J I O) : Prop :=
  (cols M p).det ≠ 0 ∧ N.map ι = (cols M p)⁻¹ * M

variable {ι : O →+* L} {ν : L → Γ} {M : Matrix J I L} {p : J → I}
    {N : Matrix J I O}

/-- The full row rank assumption makes every optimal determinant nonzero. -/
theorem optimal_ne_zero [Fintype I] (hν : Compares ι ν)
    (hM : LinearIndependent L M.row) (hp : Optimal ν M p) :
    (cols M p).det ≠ 0 := by
  obtain ⟨q,hq⟩ := (independent_iff_minor M).mp hM
  obtain ⟨x,hx⟩ := (hν _ _).mp (hp q)
  intro h
  exact hq (by rw [hx,h,zero_mul])

/-- Cramer's rule gives integral entries in the normalized matrix. -/
theorem normalize (hν : Compares ι ν) (hp : Optimal ν M p)
    (hne : (cols M p).det ≠ 0) : ∃ N, Normalized ι M p N := by
  let C := cols M p
  have hunit : IsUnit C.det := isUnit_iff_ne_zero.mpr hne
  have hentry (i : J) (j : I) : ∃ x : O, (C⁻¹ * M) i j = ι x := by
    obtain ⟨x,hx⟩ := (hν _ _).mp (hp (Function.update p i j))
    have he : cols M (Function.update p i j) = C.updateCol i (M.col j) := by
      ext u v
      by_cases h : v = i
      · subst v
        simp [cols,Matrix.col]
      · simp [cols,C,h,Function.update_of_ne]
    rw [he] at hx
    have hcr := congrFun (C.det_smul_inv_mulVec_eq_cramer (M.col j) hunit) i
    rw [Matrix.cramer_apply] at hcr
    have hcr' : C.det * (C⁻¹ * M) i j = (C.updateCol i (M.col j)).det := hcr
    exact ⟨x,mul_left_cancel₀ hne (hcr'.trans hx)⟩
  choose e he using hentry
  refine ⟨Matrix.of e,hne,?_⟩
  ext i j
  exact (he i j).symm

/-- The chosen columns of an integral normalization form the identity. -/
theorem normalized_identity (hinj : Function.Injective ι) (hn : Normalized ι M p N) :
    cols N p = 1 := by
  have hmap : (cols N p).map ι = 1 := by
    change cols (N.map ι) p = 1
    rw [hn.2]
    change (cols M p)⁻¹ * cols M p = 1
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn.1)
  ext i j
  apply hinj
  have h := congrArg (fun B : Matrix J J L => B i j) hmap
  simpa only [Matrix.map_apply, Matrix.one_apply,apply_ite ι,map_zero,map_one] using h

/-- Every maximal minor changes by the same scalar. -/
theorem normalized_minor (hn : Normalized ι M p N) (q : J → I) :
    (cols M q).det = (cols M p).det * ι (cols N q).det := by
  have h : cols M p * N.map ι = M := by
    rw [hn.2,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr hn.1),Matrix.one_mul]
  have he : cols M q = cols M p * (cols N q).map ι := by
    exact (congrArg (fun B => cols B q) h).symm
  rw [he,Matrix.det_mul,ι.map_det]
  rfl

/-- For any candidate list q, its minor is optimal precisely when its
normalized reduction survives. This includes candidates with repeated columns. -/
theorem optimal_iff_residue (hinj : Function.Injective ι)
    (π : O →+* K) (hπ : ∀ x, π x ≠ 0 ↔ IsUnit x)
    (hν : Compares ι ν) (hn : Normalized ι M p N) (q : J → I) :
    Optimal ν M q ↔ (cols (N.map π) q).det ≠ 0 := by
  have hres : (cols (N.map π) q).det = π (cols N q).det := by
    rw [π.map_det]
    rfl
  rw [hres,hπ,isUnit_iff_exists_inv]
  constructor
  · intro hq
    obtain ⟨a,ha⟩ := (hν _ _).mp (hq p)
    refine ⟨a,hinj ?_⟩
    apply mul_left_cancel₀ hn.1
    rw [map_mul,map_one,mul_one,← mul_assoc,← normalized_minor hn q]
    exact ha.symm
  · rintro ⟨a,ha⟩ r
    apply (hν _ _).mpr
    refine ⟨a * (cols N r).det,?_⟩
    rw [normalized_minor hn r,normalized_minor hn q,map_mul, mul_assoc,
      ← mul_assoc (ι _),← map_mul,ha,map_one,one_mul]

/-- Normalize, reduce, then restrict to a list of columns indexed by D.
The retained matrix has full row rank exactly when an optimal original
minor can be formed from the retained columns. -/
theorem retained_rank {D : Type*} [Fintype D] (pick : D → I)
    (hinj : Function.Injective ι)
    (π : O →+* K) (hπ : ∀ x, π x ≠ 0 ↔ IsUnit x)
    (hν : Compares ι ν) (hn : Normalized ι M p N) :
    LinearIndependent K ((N.map π).submatrix id pick).row ↔
      ∃ q : J → D, Optimal ν M (pick ∘ q) := by
  rw [independent_iff_minor]
  apply exists_congr
  intro q
  exact (optimal_iff_residue hinj π hπ hν hn (pick ∘ q)).symm

/-- The full normalized matrix always has independent residue rows. -/
theorem normalized_independent (hinj : Function.Injective ι)
    (π : O →+* K) (hn : Normalized ι M p N) :
    LinearIndependent K (N.map π).row := by
  apply independent_of_minor _ p
  change ((cols N p).map π).det ≠ 0
  rw [normalized_identity hinj hn,Matrix.map_one _ (map_zero π) (map_one π),
    Matrix.det_one]
  exact one_ne_zero

end Valuation

end WeightedCube.Minor

end

/-!
# The orthogonal basis test

An integral matrix has independent reductions precisely when it preserves
the coefficient minimum for every row combination. To include zero rows and
empty column sets, the minimum identity is written as an equivalence of
all lower-bound tests.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Minor

variable {J I L O K Γ : Type*} [Fintype J]
    [Field L] [CommRing O] [Field K] [LinearOrder Γ]

/-- The row combination evaluated in the ambient field. -/
def combination (ι : O →+* L) (N : Matrix J I O) (c : J → L) (i : I) : L :=
  ∑ j, c j * ι (N j i)

/-- Equality of the two coefficient minima, in lower-bound form. -/
def Orthogonal (ι : O →+* L) (ν : L → Γ) (N : Matrix J I O) : Prop :=
  ∀ (z : L) (c : J → L),
    (∀ i, ν z ≤ ν (combination ι N c i)) ↔ (∀ j, ν z ≤ ν (c j))

variable {ι : O →+* L} {ν : L → Γ} {N : Matrix J I O}

theorem combination_lower (hν : Compares ι ν) {c : J → L} {z : L}
    (h : ∀ j, ν z ≤ ν (c j)) (N : Matrix J I O) (i : I) :
    ν z ≤ ν (combination ι N c i) := by
  choose a ha using fun j => (hν _ _).mp (h j)
  apply (hν _ _).mpr
  refine ⟨∑ j, a j * N j i,?_⟩
  simp only [combination,ha,map_sum,map_mul,Finset.mul_sum,mul_assoc]

section Pivot

variable [DecidableEq J]

/-- A right inverse over the integral ring reconstructs every coefficient
from the selected columns. -/
theorem recover_coefficients (ι : O →+* L) (c : J → L)
    (p : J → I) (B : Matrix J J O) (hB : cols N p * B = 1) (j : J) :
    combination ι B (fun k => combination ι N c (p k)) j = c j := by
  classical
  have he (l : J) : (∑ k, N l (p k) * B k j) = if l = j then 1 else 0 := by
    change (cols N p * B) l j = _
    rw [hB,Matrix.one_apply]
  unfold combination
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,← map_mul,← map_sum,he]
  simp [apply_ite ι]

/-- A unit determinant gives the reverse norm inequality. -/
theorem orthogonal_of_unit_minor (hν : Compares ι ν) (p : J → I)
    (hp : IsUnit (cols N p).det) : Orthogonal ι ν N := by
  intro z c
  constructor
  · intro h j
    have hB := Matrix.mul_nonsing_inv _ hp
    rw [← recover_coefficients ι c p _ hB j]
    exact combination_lower hν (fun k => h (p k)) _ _
  · intro h i
    exact combination_lower hν h N i

/-- In particular every integral pivot normalization is orthogonal. -/
theorem normalized_orthogonal {M : Matrix J I L} {p : J → I}
    (hinj : Function.Injective ι) (hν : Compares ι ν)
    (hn : Normalized ι M p N) : Orthogonal ι ν N := by
  apply orthogonal_of_unit_minor hν p
  rw [normalized_identity hinj hn,Matrix.det_one]
  exact isUnit_one

end Pivot

section Residue

end Residue

end WeightedCube.Minor

end

/-!
# Interpreting the matrix tests for a field valuation

Mathlib valuations are multiplicative. We reverse their order to put
smallest additive valuations first. The subring, maximal ideal and
residue field are those supplied by Mathlib.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Valued

open Minor IsLocalRing

variable {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ]

/-- Reverse the order on a multiplicative valuation. -/
def ord (v : Valuation L Γ) (x : L) : Γᵒᵈ := OrderDual.toDual (v x)

end WeightedCube.Valued

end

/-!
# A finite maximal-minor certificate for the second cube application

For a prescribed finite set of monomials S, code every row in S ⊕ N.
The block N contains all columns with a noise variable. A retained
column either lies in N or misses at least one ordinary variable.
The transfer theorem compares two independent normalizations, over
possibly different valued fields with a common value order.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube

open MvPolynomial Minor

section FiniteCode

variable {σ J N K : Type*} [Field K]

abbrev Missing (σ : Type*) := {d : σ →₀ ℕ // ∃ i, d i = 0}

abbrev Kept (S : Finset (σ →₀ ℕ)) (N : Type*) :=
  {d : S // ∃ i, d.val i = 0} ⊕ N

def pick (S : Finset (σ →₀ ℕ)) (N : Type*) : Kept S N → (S ⊕ N) :=
  Sum.map Subtype.val id

/-- All ordinary monomials of every row are listed. -/
def Covers (S : Finset (σ →₀ ℕ)) (R : J → Row σ K N) : Prop :=
  ∀ j d, d ∉ S → coeff d (R j).1 = 0

/-- Encode in the finite list of ordinary columns and the noise block. -/
def encode (S : Finset (σ →₀ ℕ)) (K N : Type*) [Field K] :
    Row σ K N →ₗ[K] (S ⊕ N → K) where
  toFun r := Sum.elim (fun d => coeff d.1 r.1) r.2
  map_add' := by
    intro r s
    funext t
    cases t <;> simp [coeff_add]
  map_smul' := by
    intro a r
    funext t
    cases t <;> simp [coeff_smul]

/-- Encode after the proper projection. -/
def encodeKept (S : Finset (σ →₀ ℕ)) (K N : Type*) [Field K] :
    ((Missing σ → K) × (N → K)) →ₗ[K] (Kept S N → K) where
  toFun r := Sum.elim (fun d => r.1 ⟨d.val.val,d.property⟩) r.2
  map_add' := by
    intro r s
    funext t
    cases t <;> rfl
  map_smul' := by
    intro a r
    funext t
    cases t <;> rfl

def codeMatrix (S : Finset (σ →₀ ℕ)) (R : J → Row σ K N) :
    Matrix J (S ⊕ N) K := Matrix.of (encode S K N ∘ R)

theorem code_restrict (S : Finset (σ →₀ ℕ)) (R : J → Row σ K N) :
    ((codeMatrix S R).submatrix id (pick S N)).row =
      encodeKept S K N ∘ (retain σ K N ∘ R) := by
  funext j t
  cases t <;> rfl

/-- Passing from all retained coefficients to a finite covering list
preserves linear independence. -/
theorem independent_kept [Fintype J] {S : Finset (σ →₀ ℕ)}
    {R : J → Row σ K N} (hS : Covers S R) :
    LinearIndependent K ((codeMatrix S R).submatrix id (pick S N)).row ↔
      LinearIndependent K (retain σ K N ∘ R) := by
  classical
  rw [code_restrict]
  constructor
  · exact LinearIndependent.of_comp _
  · intro h
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    apply Fintype.linearIndependent_iff.mp h c
    let w := ∑ j, c j • (retain σ K N ∘ R) j
    have hw : encodeKept S K N w = 0 := by
      simpa only [w,map_sum,map_smul,Function.comp_apply] using hc
    apply Prod.ext
    · funext d
      by_cases hd : d.1 ∈ S
      · exact congrFun hw (.inl ⟨⟨d.1,hd⟩,d.2⟩)
      · let read : ((Missing σ → K) × (N → K)) →ₗ[K] K :=
          (LinearMap.proj d).comp (LinearMap.fst K _ _)
        change read (∑ j, c j • (retain σ K N ∘ R) j) = 0
        rw [map_sum]
        apply Finset.sum_eq_zero
        intro j _
        rw [map_smul]
        change c j • coeff d.1 (R j).1 = 0
        rw [hS j _ hd,smul_zero]
    · funext j
      exact congrFun hw (.inr j)

theorem noiseFree_finite [Fintype J] (R : J → Row σ K N) :
    Module.Finite K (noiseFree R) := by
  let W := Submodule.span K (Set.range R)
  let f : noiseFree R →ₗ[K] Row σ K N :=
    (LinearMap.inl K _ _).comp (noiseFree R).subtype
  let g := f.codRestrict W (fun p => p.2)
  have hg : Function.Injective g := by
    intro p q h
    exact Subtype.ext (congrArg (fun x : W => x.val.1) h)
  haveI : Module.Finite K W := Module.Finite.span_of_finite K (Set.finite_range R)
  exact FiniteDimensional.of_injective g hg

end FiniteCode

section Certificate

variable {σ J N K L O Γ : Type*} [Field K] [Field L] [CommRing O] [LinearOrder Γ]
    [Fintype J] [DecidableEq J] [Fintype N]
    {S : Finset (σ →₀ ℕ)}

/-- A raw matrix M gives the row family R after integral normalization
and reduction. Either normalization may choose its own pivot columns. -/
def Represents (ι : O →+* L) (π : O →+* K)
    (M : Matrix J (S ⊕ N) L) (R : J → Row σ K N) : Prop :=
  Covers S R ∧ ∃ p N₀, Normalized ι M p N₀ ∧ N₀.map π = codeMatrix S R

/-- The proper kernel test on the noise-free space is exactly the
existence of an optimal minor inside the finite retained column set. -/
theorem certificate_iff {ι : O →+* L} {π : O →+* K}
    {ν : L → Γ} {M : Matrix J (S ⊕ N) L} {R : J → Row σ K N}
    (hinj : Function.Injective ι) (hπ : ∀ x, π x ≠ 0 ↔ IsUnit x)
    (hν : Compares ι ν) (hm : Represents ι π M R) :
    DetectsProper (noiseFree R) ↔ ∃ q : J → Kept S N, Optimal ν M (pick S N ∘ q) := by
  classical
  obtain ⟨hS,p,N₀,hn,he⟩ := hm
  have hcode := normalized_independent hinj π hn
  rw [he] at hcode
  have hR : LinearIndependent K R := LinearIndependent.of_comp (encode S K N) hcode
  have ht := retained_rank (pick S N) hinj π hπ hν hn
  rw [he, independent_kept hS, matrix_test R hR] at ht
  exact ht

/-- Equality of the valuations of finitely many maximal minors transfers
the rank test in either direction. The coefficient and residue fields in
the two representations may differ. -/
theorem valuation_guard {K' L' O' : Type*} [Field K'] [Field L'] [CommRing O']
    {ι : O →+* L} {π : O →+* K} {ν : L → Γ}
    {ι' : O' →+* L'} {π' : O' →+* K'} {ν' : L' → Γ}
    {M : Matrix J (S ⊕ N) L} {R : J → Row σ K N}
    {M' : Matrix J (S ⊕ N) L'} {R' : J → Row σ K' N}
    (hinj : Function.Injective ι) (hπ : ∀ x, π x ≠ 0 ↔ IsUnit x)
    (hν : Compares ι ν) (hm : Represents ι π M R)
    (hinj' : Function.Injective ι') (hπ' : ∀ x, π' x ≠ 0 ↔ IsUnit x)
    (hν' : Compares ι' ν') (hm' : Represents ι' π' M' R')
    (hvals : ∀ q : J → S ⊕ N, ν (cols M q).det = ν' (cols M' q).det) :
    DetectsProper (noiseFree R) ↔ DetectsProper (noiseFree R') := by
  rw [certificate_iff hinj hπ hν hm,certificate_iff hinj' hπ' hν' hm']
  simp only [Optimal,hvals]

/-- A sharp complementary-cube corollary with the finite valuation guard.
This takes covariance and the dimension bound as inputs. Injectivity of
the reference projection is the conclusion. -/
theorem guarded_cube [Fintype σ] {F L' O' : Type*} [Field F] [Field L'] [CommRing O']
    [Algebra (Params σ K) F] [IsFractionRing (Params σ K) F]
    {ι : O →+* L} {π : O →+* K} {ν : L → Γ}
    {ι' : O' →+* L'} {π' : O' →+* F} {ν' : L' → Γ}
    {M : Matrix J (S ⊕ N) L} {R : J → Row σ K N}
    {M' : Matrix J (S ⊕ N) L'} {R' : J → Row σ F N}
    (hinj : Function.Injective ι) (hπ : ∀ x, π x ≠ 0 ↔ IsUnit x)
    (hν : Compares ι ν) (hm : Represents ι π M R)
    (hinj' : Function.Injective ι') (hπ' : ∀ x, π' x ≠ 0 ↔ IsUnit x)
    (hν' : Compares ι' ν') (hm' : Represents ι' π' M' R')
    (hvals : ∀ q : J → S ⊕ N, ν (cols M q).det = ν' (cols M' q).det)
    (hsize : Module.finrank K (noiseFree R) < 2 ^ Fintype.card σ)
    (hcov : Covariant (noiseFree R) (noiseFree R')) :
    DetectsProper (noiseFree R) := by
  haveI := noiseFree_finite R
  apply (valuation_guard hinj hπ hν hm hinj' hπ' hν' hm' hvals).mpr
  exact covariant_detects hsize hcov

end Certificate

end WeightedCube

end

/-!
# First passage to a nonconstant residue

This is the rescaling argument for transferring auxiliary tests. The
independent noise variables are absorbed into the valued coefficient field
L. The variables σ are precisely the further free displacements. Only the
finitely many roots of values occurring in the offending coefficients are
needed. A divisible value group in the ambient extension suffices.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Passage

open MvPolynomial IsLocalRing

variable {σ L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ]

def size (d : σ →₀ ℕ) : ℕ := ∑ i ∈ d.support, d i

@[simp] theorem size_zero : size (0 : σ →₀ ℕ) = 0 := by simp [size]

theorem size_ne_zero {d : σ →₀ ℕ} (hd : d ≠ 0) : size d ≠ 0 := by
  classical
  obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp hd
  have hmem : i ∈ d.support := Finsupp.mem_support_iff.mpr hi
  have hle : d i ≤ size d := Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) hmem
  exact ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hi) hle)

/-- Multiply all displacement coordinates by the same scalar. -/
def radial (a : L) : MvPolynomial σ L →+* MvPolynomial σ L :=
  eval₂Hom C (fun i => C a * X i)

theorem radial_monomial (a x : L) (d : σ →₀ ℕ) :
    radial a (monomial d x) = monomial d (x * a ^ size d) := by
  rw [radial,eval₂Hom_monomial]
  simp only [Finsupp.prod,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc,← map_pow,← map_mul]
  exact monomial_eq.symm

theorem radial_coeff (a : L) (p : MvPolynomial σ L) (d : σ →₀ ℕ) :
    coeff d (radial a p) = coeff d p * a ^ size d := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial s x =>
    rw [radial_monomial,coeff_monomial,coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [zero_mul]
  | add p q hp hq =>
    rw [map_add,coeff_add,coeff_add,hp,hq,add_mul]

section Integral

end Integral

section Crossing

end Crossing

end WeightedCube.Passage

end

/-!
# Orders in centered polynomial coordinates

The variables are displacements from the point where the jets are taken.
Order n means vanishing below total degree n. If two inputs of positive
order agree below degree n, the nonlinear part of every polynomial agrees
below degree n+1. The first derivative works in arbitrary characteristic.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Jet

open MvPolynomial Passage

variable {I J L : Type*} [Field L]

theorem size_add (d e : I →₀ ℕ) : size (d+e) = size d + size e :=
  Finsupp.sum_add_index' (h := fun _ n => n) (fun _ => rfl) (fun _ _ _ => rfl)

def Order (n : ℕ) (p : MvPolynomial I L) : Prop :=
  ∀ d, size d < n → coeff d p = 0

namespace Order

variable {n k : ℕ} {p q : MvPolynomial I L}

theorem all (p : MvPolynomial I L) : Order 0 p := fun _ h => (Nat.not_lt_zero _ h).elim

theorem zero (n : ℕ) : Order n (0 : MvPolynomial I L) := fun _ _ => coeff_zero _

theorem add (hp : Order n p) (hq : Order n q) : Order n (p+q) := by
  intro d hd
  rw [coeff_add,hp d hd,hq d hd,zero_add]

theorem sub (hp : Order n p) (hq : Order n q) : Order n (p-q) := by
  intro d hd
  rw [coeff_sub,hp d hd,hq d hd,sub_zero]

theorem sum (s : Finset J) (f : J → MvPolynomial I L) (hf : ∀ i ∈ s, Order n (f i)) :
    Order n (∑ i ∈ s, f i) := by
  intro d hd
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i hi => hf i hi d hd

theorem mul (hp : Order n p) (hq : Order k q) : Order (n+k) (p*q) := by
  classical
  intro d hd
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [← Finset.mem_antidiagonal.mp hx,size_add] at hd
  by_cases h : size x.1 < n
  · rw [hp x.1 h,zero_mul]
  · have h' : size x.2 < k := by omega
    rw [hq x.2 h',mul_zero]

theorem mul_left (hp : Order n p) (f : MvPolynomial I L) : Order n (f*p) := by
  simpa only [zero_add] using (all f).mul hp

theorem mul_right (hp : Order n p) (f : MvPolynomial I L) : Order n (p*f) :=
  hp.mul (all f)

theorem one : Order 1 p ↔ coeff 0 p = 0 := by
  refine ⟨fun hp => hp 0 (by simp),?_⟩
  intro h d hd
  have he : d = 0 := by
    by_contra hn
    exact size_ne_zero hn (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hd))
  exact he.symm ▸ h

theorem var (i : I) : Order 1 (X i : MvPolynomial I L) := one.mpr (coeff_zero_X _)

end Order

def subst (u : I → MvPolynomial J L) := eval₂Hom C u

@[simp] theorem subst_C (u : I → MvPolynomial J L) (a : L) :
    subst u (C a) = C a := eval₂Hom_C _ _ _

@[simp] theorem subst_X (u : I → MvPolynomial J L) (i : I) :
    subst u (X i) = u i := eval₂Hom_X' _ _ _

variable {u v : I → MvPolynomial J L} {n : ℕ}

theorem subst_order (p : MvPolynomial I L) (hd : ∀ i, Order n (u i - v i)) :
    Order n (subst u p - subst v p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [subst_C,subst_C,sub_self]; exact Order.zero _
  | add p q hp hq =>
    rw [map_add,map_add,add_sub_add_comm]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul,map_mul,subst_X,subst_X]
    have he : subst u p * u i - subst v p * v i =
        (subst u p - subst v p) * u i + subst v p * (u i-v i) := by
      rw [sub_mul,mul_sub,sub_add_sub_cancel]
    rw [he]
    exact (hp.mul_right _).add ((hd i).mul_left _)

theorem subst_const (p : MvPolynomial I L) (hu : ∀ i, Order 1 (u i)) :
    coeff 0 (subst u p) = coeff 0 p := by
  change constantCoeff (subst u p) = constantCoeff p
  induction p using MvPolynomial.induction_on with
  | C a => rw [subst_C,constantCoeff_C,constantCoeff_C]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,subst_X,constantCoeff_X]
    have hz : constantCoeff (u i) = 0 := Order.one.mp (hu i)
    rw [hz,mul_zero,mul_zero]

theorem subst_positive {p : MvPolynomial I L} (hu : ∀ i, Order 1 (u i))
    (hp : coeff 0 p = 0) : Order 1 (subst u p) :=
  Order.one.mpr ((subst_const p hu).trans hp)

variable [Fintype I]

/-- The derivative in the centered coordinate i. -/
def jac (p : MvPolynomial I L) (i : I) : L := coeff (Finsupp.single i 1) p

/-- Linear part applied to a polynomial displacement. -/
def lin (p : MvPolynomial I L) (u : I → MvPolynomial J L) : MvPolynomial J L :=
  ∑ i, C (jac p i) * u i

theorem lin_C (a : L) (u : I → MvPolynomial J L) : lin (C a) u = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro i _
  have h : (0 : I →₀ ℕ) ≠ Finsupp.single i 1 := Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
  simp [jac,coeff_C,h]

theorem lin_add (p q : MvPolynomial I L) (u : I → MvPolynomial J L) :
    lin (p+q) u = lin p u + lin q u := by
  simp only [lin,jac,coeff_add,map_add,add_mul,Finset.sum_add_distrib]

theorem lin_mul_X (p : MvPolynomial I L) (i : I) (u : I → MvPolynomial J L) :
    lin (p * X i) u = C (coeff 0 p) * u i := by
  classical
  unfold lin jac
  rw [Finset.sum_eq_single i]
  · rw [coeff_mul_X',if_pos,tsub_self]
    simp
  · intro j _ h
    rw [coeff_mul_X',if_neg,map_zero,zero_mul]
    simp [Ne.symm h]
  · simp

/-- Exact estimate for a nonlinear update, with no division by
factorials and no assumption on the field characteristic. -/
theorem linear_estimate (p : MvPolynomial I L) (hu : ∀ i, Order 1 (u i))
    (hv : ∀ i, Order 1 (v i)) (hd : ∀ i, Order n (u i - v i)) :
    Order (n+1) (subst u p - subst v p - lin p (fun i => u i - v i)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [subst_C,subst_C,sub_self,lin_C,sub_zero]
    exact Order.zero _
  | add p q hp hq =>
    rw [map_add,map_add,lin_add,add_sub_add_comm,add_sub_add_comm]
    exact hp.add hq
  | mul_X p i _ =>
    rw [map_mul,map_mul,subst_X,subst_X,lin_mul_X]
    have hvp : Order 1 (subst v p - C (coeff 0 p)) := by
      rw [Order.one,coeff_sub,subst_const p hv,coeff_zero_C,sub_self]
    have he : subst u p * u i - subst v p * v i - C (coeff 0 p) * (u i-v i) =
        (subst u p - subst v p) * u i + (u i-v i) * (subst v p - C (coeff 0 p)) := by
      ring
    rw [he]
    exact ((subst_order p hd).mul (hu i)).add ((hd i).mul hvp)

end WeightedCube.Jet

end
