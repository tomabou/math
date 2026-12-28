import WeightedEdmonds.Cube.Minors
import WeightedEdmonds.Valuation.Fields

/-!
# Pivot invariance for equivalent polynomial equations

A direction has a given first nonzero coordinate precisely when some
tuple satisfies the defining polynomial equations together with the
corresponding zero and nonzero requirements. This argument works for
any system of equations over a common domain.
-/

noncomputable section
namespace Weighted.Embed

open MvPolynomial Weighted.Pivot

variable {I J R A E Ω : Type} [CommRing R] [IsDomain R] [Field A]
    [Field E] [Field Ω] [Algebra E Ω]

theorem move [IsAlgClosed Ω] {φ : R →+* A} {ψ : R →+* E}
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (v : I → A) {x : I → Ω} (hx : AlgebraicIndependent E x) :
    ∃ w : I → Ω, ∀ p : MvPolynomial I R,
      eval₂Hom φ v p = 0 ↔ eval₂Hom ((algebraMap E Ω).comp ψ) w p = 0 := by
  letI : Algebra R A := φ.toAlgebra
  letI : Algebra R E := ψ.toAlgebra
  letI : Algebra R Ω := ((algebraMap E Ω).comp ψ).toAlgebra
  haveI : IsScalarTower R E Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hφ
  have hi : AlgebraicIndependent R x := hx.restrictScalars hψ
  exact transport v hi

def Describes (D : Submodule A (I → A)) (φ : R →+* A) (Q : J → MvPolynomial I R) :=
  ∀ v, v ∈ D ↔ ∀ j, eval₂Hom φ v (Q j) = eval₂Hom φ 0 (Q j)

variable [LinearOrder I]

theorem Describes.positions_le [IsAlgClosed Ω] {D : Submodule A (I → A)}
    {D' : Submodule Ω (I → Ω)} {φ : R →+* A} {ψ : R →+* E}
    {Q : J → MvPolynomial I R} (hd : Describes D φ Q)
    (hd' : Describes D' ((algebraMap E Ω).comp ψ) Q)
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    {x : I → Ω} (hx : AlgebraicIndependent E x) :
    positions D ⊆ positions D' := by
  rintro i ⟨v,hv,hi,h⟩
  obtain ⟨w,hw⟩ := move hφ hψ v hx
  have he (j) : v j = 0 ↔ w j = 0 := by simpa only [eval₂Hom_X'] using hw (X j)
  refine ⟨w,(hd' w).mpr ?_,mt (he i).mpr hi,fun j hj ↦ (he j).mp (h j hj)⟩
  intro j
  have ht := hw (Q j - C (constantCoeff (Q j)))
  rw [map_sub,map_sub,eval₂Hom_C,eval₂Hom_C,sub_eq_zero,sub_eq_zero] at ht
  rw [eval₂Hom_zero,RingHom.comp_apply]
  apply ht.mp
  have hdj := (hd v).mp hv j
  rwa [eval₂Hom_zero,RingHom.comp_apply] at hdj

theorem Describes.equal [IsAlgClosed Ω] {D D' : Submodule Ω (I → Ω)}
    {φ ψ : R →+* E} {Q : J → MvPolynomial I R}
    (hd : Describes D ((algebraMap E Ω).comp φ) Q)
    (hd' : Describes D' ((algebraMap E Ω).comp ψ) Q)
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    {x : I → Ω} (hx : AlgebraicIndependent E x) :
    positions D = positions D' :=
  Set.Subset.antisymm (hd.positions_le hd' ((algebraMap E Ω).injective.comp hφ) hψ hx)
    (hd'.positions_le hd ((algebraMap E Ω).injective.comp hψ) hφ hx)

end Weighted.Embed

end

/-!
# Retaining observations at a precision change

S is a homogeneous basis of the full list on a reference chart. T is the
list of auxiliary observations whose integrality has already been proved.
Both lists are evaluated at a generic vector of noise variables in Ω.
The coefficient field E contains the degree-zero observations, relative
to the constant field k.

This file counts the independent members of T under the hypotheses supplied
by the three groups of Section 18. The transfer to a comparison chart is
the subsequent step in WAdvance.
-/

noncomputable section

namespace Weighted.Pass

open Set Algebra MvPolynomial Weighted.Hasse Weighted.Fiber Weighted.Pivot

variable {I E Ω k : Type} [Field E] [Field Ω] [Algebra E Ω]
    {S T : Set (MvPolynomial I E)}

theorem antitone (hc : Closed S) (hg : Graded S) (hc' : Closed T) (hg' : Graded T)
    (ht : T ⊆ Algebra.adjoin E S) : space Ω hc hg ≤ space Ω hc' hg' := by
  intro v hv
  change Same S v 0 at hv
  change Same T v 0
  exact (AlgHom.eqOn_adjoin_iff.mpr hv).mono ht

variable [LinearOrder I]

theorem cancel_fin {a b c d : Cardinal} (ha : a + c = d)
    (hb : b + c = d) (hd : d < Cardinal.aleph0) : a = b := by
  obtain ⟨ha', hc⟩ := Cardinal.add_lt_aleph0_iff.mp (ha.trans_lt hd)
  have hb' := (Cardinal.add_lt_aleph0_iff.mp (hb.trans_lt hd)).1
  have he := congrArg Cardinal.toNat (ha.trans hb.symm)
  rw [Cardinal.toNat_add ha' hc, Cardinal.toNat_add hb' hc] at he
  exact (Cardinal.toNat_inj_of_lt_aleph0 ha' hb').mp (Nat.add_right_cancel he)

end Weighted.Pass

end

/-!
# A guarded precision change

Composition of the algebraic arguments of Sections 14, 16 and 18–20.
The input S consists of homogeneous generators of the full residue list.
T consists of homogeneous generators from the three retained groups, with
coefficient field E supplied by the degree-zero group. The matching
hypothesis identifies every member of T with the residue of an integral
test from L.

For each I-tuple from L one can choose *any* primitive polynomial identity
against the requested normalized row H. The numerical guard is required
only when some coefficient of this identity is a unit on the reference
chart. This test of coefficients does not require determining independence.
-/

noncomputable section

namespace Weighted.Advance

open MvPolynomial Set Algebra Weighted.Hasse Weighted.Fiber Weighted.Pivot Weighted.Transfer

variable {K I Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

def Primitive (u : Valuation K Γ) (G : I → MvPolynomial I K)
    (H : MvPolynomial I K) (Q : Polynomial (MvPolynomial I K)) : Prop :=
  (Q.map (eval₂Hom (algebraMap K (MvPolynomial I K)) G)).IsRoot H ∧
    (∀ i d, u (coeff d (Q.coeff i)) ≤ 1) ∧
    ∃ j e, u (coeff e (Q.coeff j)) = 1

def coeffTest (G : I → MvPolynomial I K) (Q : Polynomial (MvPolynomial I K)) (j : ℕ) :=
  eval₂Hom (algebraMap K (MvPolynomial I K)) G (Q.coeff j)

end Weighted.Advance

end

/-!
# Integral normalization of a polynomial test space

After evaluating any finite independent family of tests, assemble its
coefficients into a matrix. Invert a maximal absolute value minor. The
resulting tests span the same subspace and have independent residues.
The argument uses an arbitrary valuation, including a trivial valuation.
-/

noncomputable section

namespace Weighted.Gauss

open MvPolynomial WeightedCube.Minor

variable {K Γ k U I J : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} (r : Data u k) (η : I → MvPolynomial U K)
    [Fintype J]

def order (u : Valuation K Γ) (a : K) : Γᵒᵈ := OrderDual.toDual (u a)

/-- Divisibility in the integer subring agrees with comparison of values. -/
theorem order_compares (u : Valuation K Γ) : Compares u.integer.subtype (order u) := by
  intro a b
  change u b ≤ u a ↔ ∃ c : u.integer, b = a * (c : K)
  constructor
  · intro h
    by_cases ha : a = 0
    · rw [ha,u.map_zero] at h
      have hb := u.zero_iff.mp (le_antisymm h zero_le')
      exact ⟨0,by simp [hb]⟩
    · have hc : b/a ∈ u.integer := by
        rw [u.mem_integer_iff,u.map_div,div_le_one₀ (u.pos_iff.mpr ha)]
        exact h
      exact ⟨⟨b/a,hc⟩,(mul_div_cancel₀ _ ha).symm⟩
  · rintro ⟨c,rfl⟩
    rw [u.map_mul,mul_comm]
    exact mul_le_of_le_one_of_le ((u.mem_integer_iff _).mp c.2) le_rfl

/-- The coefficient matrix on a finite set containing the supports. -/
def mat (g : J → MvPolynomial U K) (S : Finset (U →₀ ℕ)) : Matrix J S K :=
  Matrix.of fun i a ↦ coeff a.val (g i)

theorem mat_indep (g : J → MvPolynomial U K) (S : Finset (U →₀ ℕ))
    (hs : ∀ i, (g i).support ⊆ S) (hi : LinearIndependent K g) :
    LinearIndependent K (mat g S).row := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply Fintype.linearIndependent_iff.mp hi c
  apply MvPolynomial.ext
  intro a
  rw [coeff_sum,coeff_zero]
  simp only [coeff_smul,smul_eq_mul]
  by_cases ha : a ∈ S
  · have eq := congrFun hc ⟨a,ha⟩
    simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,
      Matrix.row,mat,Matrix.of_apply] using eq
  · apply Finset.sum_eq_zero
    intro i _
    have he : coeff a (g i) = 0 := by
      by_contra h
      exact ha (hs i (mem_support_iff.mpr h))
    rw [he,mul_zero]

/-- Linear independence on some columns suffices. -/
theorem indep_of_mat (g : J → MvPolynomial U K) (S : Finset (U →₀ ℕ))
    (hi : LinearIndependent K (mat g S).row) : LinearIndependent K g := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply Fintype.linearIndependent_iff.mp hi c
  funext a
  have h := congrArg (coeff a.val) hc
  simpa only [coeff_sum,coeff_smul,coeff_zero,Finset.sum_apply,Pi.smul_apply,
    Pi.zero_apply,Matrix.row,mat,Matrix.of_apply] using h

/-- The normalized family, including enough information to recover
the integral unit columns (and hence all norms of linear combinations). -/
theorem Data.exists_rows [DecidableEq J] (L : Submodule K (MvPolynomial I K))
    (f : J → MvPolynomial I K) (hf : ∀ i, f i ∈ L)
    (hi : LinearIndependent K (aeval η ∘ f)) :
    ∃ (g : J → (r.test η).integer) (A : Matrix J J K) (b : J → U →₀ ℕ),
      (∀ i, (g i).val ∈ L) ∧
      (∀ i, f i = ∑ j, A i j • (g j).val) ∧
      (∀ i j, coeff (b j) (aeval η (g i).val) = if i = j then 1 else 0) ∧
      LinearIndependent k (r.residue η ∘ g) := by
  classical
  let y := aeval η ∘ f
  let S := Finset.univ.biUnion fun i ↦ (y i).support
  have hs (i) : (y i).support ⊆ S := Finset.subset_biUnion_of_mem (fun j ↦ (y j).support) (Finset.mem_univ i)
  let M := mat y S
  have hM := mat_indep y S hs hi
  obtain ⟨p,hp⟩ := exists_optimal (order u) M hM
  obtain ⟨N,hn⟩ := normalize (order_compares u) hp (optimal_ne_zero (order_compares u) hM hp)
  let A := cols M p
  let F := fun i ↦ ∑ j, A⁻¹ i j • f j
  have hF (i a) : coeff a (aeval η (F i)) = ∑ j, A⁻¹ i j * coeff a (y j) := by
    simp only [F,map_sum,map_smul,coeff_sum,coeff_smul,smul_eq_mul,y,Function.comp_apply]
  have hN (i) (a : S) : coeff a.val (aeval η (F i)) = (N i a).val := by
    rw [hF]
    exact (congrArg (fun Z : Matrix J S K ↦ Z i a) hn.2).symm
  have ho (i) : F i ∈ (r.test η).integer := by
    rw [Valuation.mem_integer_iff,test_apply,norm_le_iff]
    intro a
    by_cases ha : a ∈ S
    · rw [hN i ⟨a,ha⟩]
      exact (N i ⟨a,ha⟩).property
    · have he (j) : coeff a (y j) = 0 := by
        by_contra h
        exact ha (hs j (mem_support_iff.mpr h))
      rw [hF]
      simp [he]
  let g := fun i ↦ (⟨F i,ho i⟩ : (r.test η).integer)
  refine ⟨g,A,fun i ↦ (p i).val,fun i ↦ ?_,fun i ↦ ?_,fun i j ↦ ?_,?_⟩
  · exact L.sum_mem fun j _ ↦ L.smul_mem _ (hf j)
  · have hA : A * A⁻¹ = 1 :=
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hn.1)
    change f i = ∑ j, A i j • ∑ l, A⁻¹ j l • f l
    simp_rw [Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul,← Matrix.mul_apply,hA,Matrix.one_apply,ite_smul,one_smul,zero_smul]
    simp
  · change coeff (p j).val (aeval η (F i)) = _
    rw [hN]
    have hid : N i (p j) = (1 : Matrix J J u.integer) i j :=
      congrArg (fun Z : Matrix J J u.integer ↦ Z i j) (normalized_identity u.integer.subtype_injective hn)
    rw [hid,Matrix.one_apply]
    split <;> rfl
  · apply indep_of_mat _ S
    have hm : mat (r.residue η ∘ g) S = N.map r.red := by
      ext i a
      change coeff a.val (map r.red (r.form η (g i))) = r.red (N i a)
      rw [coeff_map]
      congr 1
      apply u.integer.subtype_injective
      rw [← coeff_map]
      change coeff a.val (inc u U (r.form η (g i))) = _
      rw [form_spec]
      exact hN i a
    rw [hm]
    exact normalized_independent u.integer.subtype_injective r.red hn

end Weighted.Gauss

end

/-!
# The residue-degree bound for actual polynomial tuples

Individual ambient degrees ≤ d and full algebraic independence are
sufficient. The statement is insensitive to the number of ambient
variables, as required when the restrictions are enlarged.
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial Algebra Module

variable {K Γ k U I : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} (r : Data u k) (η : I → MvPolynomial U K)

theorem degree_at {d B : ℕ} {j : U} (hd : ∀ i, degreeOf j (η i) ≤ d)
    (f : MvPolynomial I K) (hf : f.totalDegree ≤ B) :
    degreeOf j (aeval η f) ≤ d*B := by
  conv_lhs => rw [as_sum f]
  rw [map_sum]
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le_iff.mpr
  intro a ha
  rw [aeval_monomial,MvPolynomial.algebraMap_eq]
  apply (degreeOf_C_mul_le _ _ _).trans
  unfold Finsupp.prod
  apply (degreeOf_prod_le _ _ _).trans
  have hsize : ∑ i ∈ a.support, a i ≤ B := (Finset.sup_le_iff.mp hf) a ha
  refine le_trans (Finset.sum_le_sum fun i _ ↦
    (degreeOf_pow_le j (η i) (a i)).trans (Nat.mul_le_mul_left _ (hd i))) ?_
  rw [← Finset.sum_mul,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ hsize

theorem Data.degree_residue (p : (r.test η).integer) (j : U) :
    degreeOf j (r.residue η p) ≤ degreeOf j (aeval η p.val) := by
  rw [← form_spec,degreeOf_le_iff]
  intro a ha
  apply degreeOf_le_iff.mp le_rfl a
  rw [mem_support_iff,residue,RingHom.comp_apply,coeff_map] at ha
  rw [inc,mem_support_iff,coeff_map,map_ne_zero_iff _ u.integer.subtype_injective]
  exact fun hz ↦ ha (by rw [hz,map_zero])

/-- The normalized test rows have the expected count and bounded degree. -/
theorem Data.many [Fintype I] (hi : AlgebraicIndependent K η) (B : ℕ) :
    ∃ g : Fin ((B+Fintype.card I).choose (Fintype.card I)) → (r.test η).integer,
      (∀ i, (g i).val.totalDegree ≤ B) ∧ LinearIndependent k (r.residue η ∘ g) := by
  classical
  let L := restrictTotalDegree I K B
  let b := Module.finBasis K L
  let f := L.subtype ∘ b
  have hf : LinearIndependent K f :=
    b.linearIndependent.map' L.subtype (LinearMap.ker_eq_bot.mpr L.subtype_injective)
  have h : LinearIndependent K (aeval η ∘ f) :=
    hf.map' (aeval η).toLinearMap (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨g,_,_,hg,_,_,hgi⟩ := r.exists_rows η L f (fun i ↦ (b i).property) h
  have e : (B+Fintype.card I).choose (Fintype.card I) = finrank K L := by
    rw [Weighted.Count.finrank_total, Nat.add_comm B, Nat.choose_symm_add]
  rw [e]
  exact ⟨g, fun i ↦ (mem_restrictTotalDegree _ _ _).mp (hg i), hgi⟩

/-- A generating set of a subalgebra contains a full transcendence basis. -/
theorem choose_generators {S : Set (MvPolynomial U k)}
    (he : trdeg k (adjoin k S) = Cardinal.mk I) :
    ∃ y : I → MvPolynomial U k, (∀ i, y i ∈ S) ∧ AlgebraicIndependent k y := by
  let A := adjoin k S
  let B := (Subtype.val : A → MvPolynomial U k) ⁻¹' S
  have heq : adjoin k B = ⊤ := adjoin_adjoin_coe_preimage
  haveI : Algebra.IsAlgebraic (adjoin k B) A := by
    constructor
    intro z
    have hz : z ∈ adjoin k B := by rw [heq]; trivial
    exact isAlgebraic_algebraMap (⟨z,hz⟩ : adjoin k B)
  obtain ⟨T,hT,hb⟩ := exists_isTranscendenceBasis_subset (R := k) B
  obtain ⟨e⟩ := Cardinal.eq.mp (hb.cardinalMk_eq_trdeg.trans he).symm
  exact ⟨fun i ↦ (e i).val.val,fun i ↦ hT (e i).property,
    (hb.1.comp e e.injective).map' (f := A.val) (fun _ _ h ↦ Subtype.ext h)⟩

/-- The unit tests can be chosen from the bounded test space.
The independent family has one member per test coordinate. -/
theorem Data.independent_units [Fintype I] [Finite U]
    (hi : AlgebraicIndependent K η) {d B : ℕ}
    (hr : 1 ≤ Fintype.card I) (hd : 1 ≤ d) (hb : Weighted.Chart.testDegree (Fintype.card I) d ≤ B)
    (h : ∀ j i, degreeOf j (η i) ≤ d) :
    ∃ f : I → (r.test η).integer, (∀ i, (f i).val.totalDegree ≤ B) ∧
      AlgebraicIndependent k (r.residue η ∘ f) := by
  obtain ⟨g,hg,hgi⟩ := r.many η hi B
  let y := r.residue η ∘ g
  let A := adjoin k (Set.range y)
  have hA : A ≤ r.residues η := by
    apply adjoin_le
    rintro _ ⟨i,rfl⟩
    exact r.residue_mem η _
  have hl : trdeg k A ≤ Fintype.card I := by
    rw [← Cardinal.mk_fintype]
    exact (trdeg_le_of_injective (Subalgebra.inclusion hA)
      (Subalgebra.inclusion_injective hA)).trans (r.residue_le η)
  have he : trdeg k A = Cardinal.mk I := by
    rw [Cardinal.mk_fintype]
    apply Weighted.Chart.trdeg_box hr hd hb A hl y (fun i ↦ subset_adjoin (Set.mem_range_self i)) hgi
    · intro i j
      exact (r.degree_residue η (g i) j).trans (degree_at η (h j) _ (hg i))
    · exact Fintype.card_fin _
  obtain ⟨z,hz,hi'⟩ := choose_generators he
  choose a ha using hz
  refine ⟨g ∘ a, fun i ↦ hg _, ?_⟩
  change AlgebraicIndependent k (y ∘ a)
  rw [show y ∘ a = z from funext ha]
  exact hi'

end Weighted.Gauss

end

/-!
# A single score for simultaneous equality of all row norms

The score is the largest multiplicative valuation of a full minor,
corresponding to the smallest additive valuation of a full minor.
-/

noncomputable section
namespace Weighted.Gauss

open Matrix WeightedCube.Minor

variable {K Γ C D J : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [Fintype J] [DecidableEq J] [Fintype C] [Fintype D]
    (u : Valuation K Γ) (M : Matrix J C K) (N : Matrix J D K)

def score (u : Valuation K Γ) (M : Matrix J C K) : Γ :=
  Finset.univ.sup (fun p : J → C ↦ u (cols M p).det)

def Dominates (u : Valuation K Γ) (M : Matrix J C K) (N : Matrix J D K) : Prop :=
  ∀ (a : J → K) (z : K), (∀ i, u ((a ᵥ* M) i) ≤ u z) → (∀ i, u ((a ᵥ* N) i) ≤ u z)

theorem score_eq {p : J → C} (hp : Optimal (order u) M p) :
    score u M = u (cols M p).det :=
  le_antisymm (Finset.sup_le fun q _ ↦ hp q) (Finset.le_sup (f := fun p ↦ u (cols M p).det)
    (Finset.mem_univ p))

theorem score_pos (hi : LinearIndependent K M.row) : 0 < score u M := by
  obtain ⟨p,hp⟩ := exists_optimal (order u) M hi
  rw [score_eq u M hp]
  exact u.pos_iff.mpr (optimal_ne_zero (order_compares u) hi hp)

omit [Fintype D] in
theorem normalize_both (hi : LinearIndependent K M.row) (h : Dominates u M N)
    {p : J → C} (hp : Optimal (order u) M p) :
    ∃ (B : Matrix J C u.integer) (E : Matrix J D u.integer),
      Normalized u.integer.subtype M p B ∧ E.map u.integer.subtype = (cols M p)⁻¹ * N := by
  obtain ⟨B,hB⟩ := normalize (order_compares u) hp (optimal_ne_zero (order_compares u) hi hp)
  have ho (i : J) (j : D) : u (((cols M p)⁻¹ * N) i j) ≤ 1 := by
    rw [← u.map_one]
    apply h ((cols M p)⁻¹ i) 1 _ j
    intro b
    change u (((cols M p)⁻¹ * M) i b) ≤ _
    rw [← hB.2,u.map_one]
    exact (B i b).property
  refine ⟨B,Matrix.of (fun i j ↦ ⟨_, ho i j⟩),hB,?_⟩
  rfl

omit [Fintype C] [Fintype D] in
theorem joint_minor {p : J → C} {E : Matrix J D u.integer}
    (hn : (cols M p).det ≠ 0) (he : E.map u.integer.subtype = (cols M p)⁻¹ * N)
    (q : J → D) :
    (cols N q).det = (cols M p).det * u.integer.subtype (cols E q).det := by
  have h : cols M p * E.map u.integer.subtype = N := by
    rw [he,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),
      Matrix.one_mul]
  have heq : cols N q = cols M p * (cols E q).map u.integer.subtype :=
    (congrArg (fun T ↦ cols T q) h).symm
  rw [heq,Matrix.det_mul,u.integer.subtype.map_det]
  rfl

theorem score_le (hi : LinearIndependent K M.row) (h : Dominates u M N) :
    score u N ≤ score u M := by
  obtain ⟨p,hp⟩ := exists_optimal (order u) M hi
  obtain ⟨_,E,hb,he⟩ := normalize_both u M N hi h hp
  rw [score_eq u M hp]
  apply Finset.sup_le
  intro q _
  rw [joint_minor u M N hb.1 he q,u.map_mul]
  rw [mul_comm]
  exact mul_le_of_le_one_of_le ((u.mem_integer_iff _).mp (cols E q).det.property) le_rfl

/-- M controls N. Equality of the two finite scores rules out
strict decrease of the norm of any row combination. -/
theorem reverse_of_score (hi : LinearIndependent K M.row) (hj : LinearIndependent K N.row)
    (h : Dominates u M N) (eq : score u M = score u N) : Dominates u N M := by
  obtain ⟨p,hp⟩ := exists_optimal (order u) M hi
  obtain ⟨q,hq⟩ := exists_optimal (order u) N hj
  obtain ⟨B,E,hb,he⟩ := normalize_both u M N hi h hp
  have hu : IsUnit (cols E q).det := by
    rw [Valuation.Integers.isUnit_iff_valuation_eq_one (Valuation.integer.integers u)]
    rw [score_eq u M hp,score_eq u N hq,joint_minor u M N hb.1 he q,u.map_mul] at eq
    apply mul_left_cancel₀ (u.pos_iff.mpr hb.1).ne'
    rw [mul_one]
    exact eq.symm
  have heo := orthogonal_of_unit_minor (order_compares u) q hu
  have hbo := normalized_orthogonal u.integer.subtype_injective (order_compares u) hb
  intro a z hz
  let c := a ᵥ* cols M p
  have he' : c ᵥ* E.map u.integer.subtype = a ᵥ* N := by
    unfold c
    rw [he,vecMul_vecMul,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr hb.1),Matrix.one_mul]
  have hb' : c ᵥ* B.map u.integer.subtype = a ᵥ* M := by
    unfold c
    rw [hb.2,vecMul_vecMul,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr hb.1),Matrix.one_mul]
  rw [← he'] at hz
  rw [← hb']
  exact (hbo z c).mpr ((heo z c).mp hz)

theorem score_iff (hi : LinearIndependent K M.row) (hj : LinearIndependent K N.row)
    (h : Dominates u M N) : score u M = score u N ↔ Dominates u N M :=
  ⟨reverse_of_score u M N hi hj h,fun he ↦ (score_le u N M hj he).antisymm (score_le u M N hi h)⟩

end Weighted.Gauss

end

/-!
# The nested comparison theorem

For an integral substitution δ specializing a tuple η, agreement of
values on bounded-degree polynomial tests forces agreement on all tests.
No restriction on the degree of δ is needed. The individual-degree
bound is only imposed on the smaller tuple. The large tuple need not be
assumed algebraically independent.
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial Algebra

variable {K Γ k U V I : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} (r : Data u k) (η : I → MvPolynomial U K)
    (δ : U → MvPolynomial V u.integer)

theorem sub_aeval : (sub δ).comp (aeval η) = aeval (sub δ ∘ η) := by
  apply algHom_ext
  intro i
  rw [AlgHom.comp_apply,aeval_X,aeval_X]
  rfl

theorem Data.residue_sub (p : (r.test η).integer) (q : (r.test (sub δ ∘ η)).integer)
    (e : p.val = q.val) :
    r.specialize δ (r.residue η p) = r.residue (sub δ ∘ η) q := by
  have ho : inc u V (bind₁ δ (r.form η p)) = aeval (sub δ ∘ η) q.val := by
    rw [← sub_form,r.form_spec,e,← AlgHom.comp_apply,sub_aeval]
  rw [r.residue_spec _ q _ ho,map_bind₁]
  rfl

include r in
theorem Data.nested [Fintype I] [Finite V]
    (hi : AlgebraicIndependent K (sub δ ∘ η)) {d B : ℕ}
    (hr : 1 ≤ Fintype.card I) (hd : 1 ≤ d) (hb : Weighted.Chart.testDegree (Fintype.card I) d ≤ B)
    (h : ∀ j i, degreeOf j (sub δ (η i)) ≤ d)
    (he : ∀ f : MvPolynomial I K, f.totalDegree ≤ B → norm u (sub δ (aeval η f)) = norm u (aeval η f))
    (f : MvPolynomial I K) : norm u (sub δ (aeval η f)) = norm u (aeval η f) := by
  obtain ⟨p,hp,hi'⟩ := r.independent_units (sub δ ∘ η) hi hr hd hb h
  have hh (i) : (p i).val ∈ (r.test η).integer := by
    rw [Valuation.mem_integer_iff,test_apply,← he _ (hp i),← AlgHom.comp_apply,sub_aeval]
    exact (p i).property
  let q := fun i ↦ (⟨(p i).val,hh i⟩ : (r.test η).integer)
  let z := fun i ↦ (⟨_,r.residue_mem η (q i)⟩ : r.residues η)
  apply r.norm_preserved η δ _ f
  apply Weighted.Residue.injective_of_trdeg (x := z)
  · simpa only [Cardinal.lift_id] using r.residue_le η
  · have ea : (r.specialize δ).comp (r.residues η).val ∘ z =
        r.residue (sub δ ∘ η) ∘ p := funext fun i ↦ r.residue_sub η δ (q i) (p i) rfl
    rw [ea]
    exact hi'

end Weighted.Gauss

end

/-!
# Independent noise in the ambient polynomial ring

Use a fresh family of variables, one per test coordinate. Arbitrary
integral substitutions on the chart variables commute with adjoining the
noise. This directly instantiates the bounded-to-unbounded comparison.
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial

variable {K Γ k U V I : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} (r : Data u k) (Y : I → MvPolynomial U K)
    (δ : U → MvPolynomial V u.integer)

def noisy (Y : I → MvPolynomial U K) (s : K) (i : I) : MvPolynomial (U ⊕ I) K :=
  rename Sum.inl (Y i) + C s * X (.inr i)

theorem independent_noise {s : K} (hs : s ≠ 0) :
    AlgebraicIndependent K (noisy Y s) := by
  let z : U → MvPolynomial I K := fun _ ↦ 0
  let f : U ⊕ I → MvPolynomial I K :=
    Sum.elim z (fun i ↦ C s⁻¹ * (X i - aeval z (Y i)))
  have he : (aeval f).comp (aeval (noisy Y s)) = AlgHom.id K (MvPolynomial I K) := by
    apply algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,noisy,map_add,aeval_rename,map_mul,aeval_C,aeval_X,
      MvPolynomial.algebraMap_eq]
    change aeval z (Y i) + C s * (C s⁻¹ * (X i - aeval z (Y i))) = X i
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hs,map_one,one_mul,add_sub_cancel]
  exact Function.LeftInverse.injective (g := aeval f) (fun p ↦ DFunLike.congr_fun he p)

theorem degree_away (p : MvPolynomial U K) (i : I) :
    degreeOf (Sum.inr i) (rename Sum.inl p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => rw [rename_C,degreeOf_C]
  | add x y hx hy =>
    rw [map_add]
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (by simp [hx,hy]))
  | mul_X x j hx =>
    rw [map_mul,rename_X]
    exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by simp [hx,degreeOf_X]))

theorem noisy_degree (s : K) {d : ℕ} (hd : 1 ≤ d) (h : ∀ j i, degreeOf j (Y i) ≤ d)
    (j : U ⊕ I) (i : I) : degreeOf j (noisy Y s i) ≤ d := by
  classical
  apply (degreeOf_add_le _ _ _).trans
  refine max_le ?_ ((degreeOf_C_mul_le _ _ _).trans ?_)
  · cases j with
    | inl a => rw [degreeOf_rename_of_injective Sum.inl_injective]; exact h _ _
    | inr a => rw [degree_away]; exact Nat.zero_le _
  · rw [degreeOf_X]
    split <;> omega

def keep (I : Type) (δ : U → MvPolynomial V u.integer) :
    U ⊕ I → MvPolynomial (V ⊕ I) u.integer :=
  Sum.elim (rename Sum.inl ∘ δ) (fun i ↦ X (.inr i))

theorem sub_keep_left (p : MvPolynomial U K) :
    sub (keep I δ) (rename Sum.inl p) = rename Sum.inl (sub δ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [rename_C,sub_C,sub_C,rename_C]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | mul_X x j hx =>
    rw [map_mul,map_mul,hx,map_mul,map_mul,rename_X]
    congr 1
    simp [sub,keep,inc,map_rename]

theorem noisy_sub (s : K) :
    sub (keep I δ) ∘ noisy Y s = noisy (sub δ ∘ Y) s := by
  funext i
  rw [Function.comp_apply,noisy,map_add,map_mul,sub_C,sub_keep_left]
  simp [noisy,sub,keep,inc]

include r in
/-- Bounded tests on nested noisy polynomial charts determine all tests. -/
theorem Data.nested_noisy [Fintype I] [Finite V]
    {s : K} (hs : s ≠ 0) {d B : ℕ}
    (hr : 1 ≤ Fintype.card I) (hd : 1 ≤ d) (hb : Weighted.Chart.testDegree (Fintype.card I) d ≤ B)
    (h : ∀ j i, degreeOf j (sub δ (Y i)) ≤ d)
    (he : ∀ f : MvPolynomial I K, f.totalDegree ≤ B →
      norm u (aeval (noisy (sub δ ∘ Y) s) f) = norm u (aeval (noisy Y s) f))
    (f : MvPolynomial I K) :
      norm u (aeval (noisy (sub δ ∘ Y) s) f) = norm u (aeval (noisy Y s) f) := by
  have hh := sub_aeval (noisy Y s) (keep I δ)
  rw [noisy_sub] at hh
  rw [← hh,AlgHom.comp_apply]
  apply r.nested (noisy Y s) (keep I δ) _ hr hd hb _ _ f
  · rw [noisy_sub]; exact independent_noise _ hs
  · exact (show ∀ j i, degreeOf j ((sub (keep I δ) ∘ noisy Y s) i) ≤ d from by
      rw [noisy_sub]; exact noisy_degree _ _ hd h)
  · intro p hp
    rw [← AlgHom.comp_apply,hh]
    exact he _ hp

end Weighted.Gauss

end

/-!
# Determinant scores for actual polynomial charts

Fix an arbitrary basis of the space of polynomial tests through a
specified degree, for instance the monomials. Its evaluations have
finitely many coefficients. A single finite maximum over those columns
captures the simultaneous comparison of all Gauss norms.
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial Matrix Module
open scoped Classical

variable {K Γ k U V I J : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    (u : Valuation K Γ) [Fintype J] [DecidableEq J]
    {L : Submodule K (MvPolynomial I K)} (b : Basis J K L)
    (η : I → MvPolynomial U K) (ζ : I → MvPolynomial V K)

def values : J → MvPolynomial U K := aeval η ∘ L.subtype ∘ b

def active : Finset (U →₀ ℕ) := Finset.univ.biUnion fun i ↦ (values b η i).support

def matrix : Matrix J (active b η) K := mat (values b η) (active b η)

def measure : Γ := score u (matrix b η)

omit [DecidableEq J] in
theorem active_subset (i : J) : (values b η i).support ⊆ active b η :=
  Finset.subset_biUnion_of_mem (fun j ↦ (values b η j).support) (Finset.mem_univ i)

omit [DecidableEq J] in
theorem matrix_indep (hi : AlgebraicIndependent K η) :
    LinearIndependent K (matrix b η).row := by
  apply mat_indep _ _ (active_subset b η)
  have hf := b.linearIndependent.map' L.subtype (LinearMap.ker_eq_bot.mpr L.subtype_injective)
  exact hf.map' (aeval η).toLinearMap (LinearMap.ker_eq_bot.mpr hi)

def testRow (a : J → K) : L := ∑ j, a j • b j

omit [DecidableEq J] in
theorem testRow_coeff (a : J → K) (e : U →₀ ℕ) :
    coeff e (aeval η (testRow b a).val) = ∑ i, a i * coeff e (values b η i) := by
  change coeff e (aeval η (L.subtype (testRow b a))) = _
  simp only [testRow,map_sum,map_smul,coeff_sum,coeff_smul,smul_eq_mul,values,Function.comp_apply]

omit [DecidableEq J] in
theorem testRow_le (a : J → K) (z : K) :
    norm u (aeval η (testRow b a).val) ≤ u z ↔
      ∀ i, u ((a ᵥ* matrix b η) i) ≤ u z := by
  rw [norm_le_iff]
  constructor
  · intro h e
    have he := h e.val
    rw [testRow_coeff] at he
    exact he
  · intro h e
    rw [testRow_coeff]
    by_cases he : e ∈ active b η
    · exact h ⟨e,he⟩
    · have hh (j) : coeff e (values b η j) = 0 := by
        by_contra hn
        exact he (active_subset b η j (mem_support_iff.mpr hn))
      simp [hh]

omit [DecidableEq J] in
theorem dominates_iff :
    Dominates u (matrix b η) (matrix b ζ) ↔
      ∀ f ∈ L, norm u (aeval ζ f) ≤ norm u (aeval η f) := by
  constructor
  · intro h f hf
    let p := (⟨f,hf⟩ : L)
    let a := fun i ↦ b.repr p i
    obtain ⟨e,he⟩ := attains u (aeval η f)
    have eq : (testRow b a).val = f := congrArg Subtype.val (b.sum_repr p)
    rw [he,← eq, testRow_le]
    apply h
    rw [← testRow_le,eq,he]
  · intro h a z hz
    apply (testRow_le u b ζ a z).mp
    exact (h _ (testRow b a).property).trans ((testRow_le u b η a z).mpr hz)

theorem measure_pos (hi : AlgebraicIndependent K η) : 0 < measure u b η :=
  score_pos u _ (matrix_indep b η hi)

theorem measure_le (hi : AlgebraicIndependent K η)
    (h : ∀ f ∈ L, norm u (aeval ζ f) ≤ norm u (aeval η f)) :
    measure u b ζ ≤ measure u b η :=
  score_le u _ _ (matrix_indep b η hi) ((dominates_iff u b η ζ).mpr h)

theorem measure_eq_iff (hi : AlgebraicIndependent K η) (hj : AlgebraicIndependent K ζ)
    (h : ∀ f ∈ L, norm u (aeval ζ f) ≤ norm u (aeval η f)) :
    measure u b η = measure u b ζ ↔
      ∀ f ∈ L, norm u (aeval ζ f) = norm u (aeval η f) := by
  rw [measure,measure,score_iff _ _ _ (matrix_indep b η hi) (matrix_indep b ζ hj)
    ((dominates_iff u b η ζ).mpr h),dominates_iff]
  exact ⟨fun he f hf ↦ (h f hf).antisymm (he f hf),fun he f hf ↦ (he f hf).ge⟩

end Weighted.Gauss

end
