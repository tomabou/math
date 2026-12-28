import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Valuation.Basic

/-!
# Counting bounded polynomials and finding relations

The counts apply to the tests for residue algebraicity and numerical guards
in Sections 10 and 20. Later we use the same argument for polynomials
of degree at most one in each variable.
-/

noncomputable section

namespace Weighted.Count

open MvPolynomial

variable {I J K : Type*} [Field K]

/-- Fill the unused part of the total degree with one extra variable. -/
def padEquiv (I : Type*) (d : ℕ) :
    {e : I →₀ ℕ // e.sum (fun _ ↦ id) ≤ d} ≃
    {e : Option I →₀ ℕ // e.sum (fun _ ↦ id) = d} where
  toFun x := ⟨Finsupp.optionElim (d - x.val.sum (fun _ ↦ id)) x.val, by
    rw [Finsupp.sum_option_index _ _ (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.optionElim_apply_none, Finsupp.some_optionElim]
    exact Nat.sub_add_cancel x.property⟩
  invFun x := ⟨x.val.some, by
    have hh := x.property
    rw [Finsupp.sum_option_index _ _ (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at hh
    exact (Nat.le_add_left _ _).trans_eq hh⟩
  left_inv x := Subtype.ext (Finsupp.some_optionElim _ _)
  right_inv x := by
    have hh := x.property
    rw [Finsupp.sum_option_index _ _ (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at hh
    apply Subtype.ext
    change Finsupp.optionElim (d - x.val.some.sum (fun _ ↦ id)) x.val.some = x.val
    have h' : d - x.val.some.sum (fun _ ↦ id) = x.val none := by
      exact Nat.sub_eq_of_eq_add hh.symm
    rw [h', Finsupp.optionElim_some]

theorem finrank_total (K I : Type*) [Field K] [Fintype I] (d : ℕ) :
    Module.finrank K (restrictTotalDegree I K d) = (Fintype.card I + d).choose d := by
  classical
  let h := (padEquiv I d).trans (Sym.equivNatSum (Option I) d).symm
  unfold restrictTotalDegree
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)]
  change Nat.card {e : I →₀ ℕ // e.sum (fun _ ↦ id) ≤ d} = _
  rw [Nat.card_congr h, Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_option]
  rw [show Fintype.card I + 1 + d - 1 = Fintype.card I + d by omega]

theorem total_prod (s : Finset I) (g : I → MvPolynomial J K) :
    (∏ i ∈ s, g i).totalDegree ≤ ∑ i ∈ s, (g i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- Substitution multiplies the degree bound. -/
theorem degree_subst {u d : ℕ} (g : I → MvPolynomial J K)
    (hg : ∀ i, (g i).totalDegree ≤ u) (f : MvPolynomial I K)
    (hf : f.totalDegree ≤ d) : (aeval g f).totalDegree ≤ u * d := by
  have hm (a : I →₀ ℕ) (ha : a ∈ f.support) :
      (aeval g (monomial a (coeff a f))).totalDegree ≤ u * d := by
    rw [aeval_monomial, MvPolynomial.algebraMap_eq]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    unfold Finsupp.prod
    refine (total_prod a.support _).trans ?_
    have hsize : ∑ i ∈ a.support, a i ≤ d :=
      (Finset.sup_le_iff.mp hf) a ha
    refine le_trans (Finset.sum_le_sum fun i _ ↦
      (totalDegree_pow (g i) (a i)).trans (Nat.mul_le_mul_left _ (hg i))) ?_
    rw [← Finset.sum_mul, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hsize
  conv_lhs => arg 1; arg 2; rw [as_sum f]
  rw [map_sum]
  exact (totalDegree_finset_sum _ _).trans (Finset.sup_le_iff.mpr hm)

/-- Restrict substitution to bounded input and output spaces, then take a
nonzero kernel vector. No extension field or genericity is required. -/
theorem ker_subst [Fintype J] (g : I → MvPolynomial J K) (d : ℕ)
    (S : Submodule K (MvPolynomial I K)) [Module.Finite K S]
    (hm : ∀ f ∈ S, (aeval g f).totalDegree ≤ d)
    (hc : (Fintype.card J + d).choose d < Module.finrank K S) :
    ∃ f ∈ S, f ≠ 0 ∧ aeval g f = 0 := by
  let T := restrictTotalDegree J K d
  let L : S →ₗ[K] T := LinearMap.codRestrict T ((aeval g).toLinearMap.domRestrict S)
    (fun f ↦ (mem_restrictTotalDegree J d _).mpr (hm f.val f.property))
  have hdim : Module.finrank K T < Module.finrank K S := by
    rw [show T = restrictTotalDegree J K d from rfl, finrank_total]; exact hc
  obtain ⟨f, h, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hdim)
  exact ⟨f.val, f.property, fun h0 ↦ hne (Subtype.ext h0),
    congrArg Subtype.val (LinearMap.mem_ker.mp h)⟩

theorem relation_total [Fintype I] [Fintype J] {u d : ℕ} (g : I → MvPolynomial J K)
    (hg : ∀ i, (g i).totalDegree ≤ u)
    (hc : (Fintype.card J + u * d).choose (u * d) < (Fintype.card I + d).choose d) :
    ∃ f : MvPolynomial I K, f.totalDegree ≤ d ∧ f ≠ 0 ∧ aeval g f = 0 := by
  have hdim : (Fintype.card J + u * d).choose (u * d) <
      Module.finrank K (restrictTotalDegree I K d) := by
    rw [finrank_total]; exact hc
  obtain ⟨f, h, hp⟩ := ker_subst g (u * d) _ (fun f hf ↦
    degree_subst g hg f ((mem_restrictTotalDegree I d f).mp hf)) hdim
  exact ⟨f, (mem_restrictTotalDegree I d f).mp h, hp⟩

def boxEquiv (I : Type*) [Fintype I] (d : ℕ) :
    {a : I →₀ ℕ // ∀ i, a i ≤ d} ≃ (I → Fin (d+1)) where
  toFun a i := ⟨a.val i, Nat.lt_succ_of_le (a.property i)⟩
  invFun b := ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ (b i).val), by
    intro i
    simpa using (Nat.le_of_lt_succ (b i).isLt)⟩
  left_inv a := by apply Subtype.ext; ext; simp
  right_inv b := by ext; simp

theorem finrank_box (K I : Type*) [CommRing K] [Nontrivial K] [Fintype I] (d : ℕ) :
    Module.finrank K (restrictDegree I K d) = (d+1) ^ Fintype.card I := by
  classical
  unfold restrictDegree
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)]
  change Nat.card {a : I →₀ ℕ // ∀ i, a i ≤ d} = _
  rw [Nat.card_congr (boxEquiv I d), Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_fin,
    Nat.card_eq_fintype_card]

theorem multi_total [Fintype I] {f : MvPolynomial I K} (hf : f ∈ restrictDegree I K 1) :
    f.totalDegree ≤ Fintype.card I := by
  refine Finset.sup_le_iff.mpr fun a ha ↦ ?_
  change a.sum (fun _ ↦ id) ≤ Fintype.card I
  rw [Finsupp.sum_fintype a _ (fun _ ↦ rfl)]
  calc
    _ ≤ ∑ _i : I, 1 := Finset.sum_le_sum fun i _ ↦
      (mem_restrictDegree I f 1).mp hf a ha i
    _ = Fintype.card I := by simp

/-- The counting argument giving the low-arity universal equations. -/
theorem relation_multiaffine [Fintype I] [Fintype J] {u : ℕ}
    (g : I → MvPolynomial J K) (hg : ∀ i, (g i).totalDegree ≤ u)
    (hc : (Fintype.card J + u * Fintype.card I).choose (u * Fintype.card I) <
      2 ^ Fintype.card I) :
    ∃ f : MvPolynomial I K, (∀ i, degreeOf i f ≤ 1) ∧ f ≠ 0 ∧ aeval g f = 0 := by
  have hdim : (Fintype.card J + u * Fintype.card I).choose (u * Fintype.card I) <
      Module.finrank K (restrictDegree I K 1) := by
    rw [finrank_box]; exact hc
  obtain ⟨f, h, hp⟩ := ker_subst g (u * Fintype.card I) _
    (fun f hf ↦ degree_subst g hg f (multi_total hf)) hdim
  exact ⟨f, fun i ↦ degreeOf_le_iff.mpr fun a ha ↦
    (mem_restrictDegree I f 1).mp h a ha i, hp⟩

end Weighted.Count

end

/-!
# Specialization without loss of nonzero residues

These are algebraic steps in Sections 10, 11 and 16. In the application the
source algebra is the domain of residues of integral tests. The algebra map
is specialization at the chosen constants. No finite generation hypothesis
on this algebra is needed.

The valuation inequalities giving such a map are separate hypotheses of
the application. This file does not construct the chart-search algorithm.
-/

noncomputable section

namespace Weighted.Residue

open Function Set Algebra MvPolynomial

universe u v w u'

section Specialize

variable {k : Type u} [CommRing k]
variable {A : Type v} [CommRing A] [Algebra k A]
variable {B : Type w} [CommRing B] [Algebra k B]
variable {ι : Type u'} {x : ι → A}

/-- A specialized algebraically independent tuple prevents any nonzero
element of its original polynomial algebra from specializing to zero. -/
theorem adjoin_ne_zero (σ : A →ₐ[k] B) (hi : AlgebraicIndependent k (σ ∘ x))
    {r : A} (hr : r ∈ adjoin k (range x)) (hne : r ≠ 0) : σ r ≠ 0 := by
  rw [adjoin_range_eq_range_aeval, AlgHom.mem_range] at hr
  obtain ⟨p, rfl⟩ := hr
  have he : (aeval (σ ∘ x) : MvPolynomial ι k →ₐ[k] B) = σ.comp (aeval x) := by
    ext
    simp
  intro hz
  have hp : p = 0 := hi.eq_zero_of_aeval_eq_zero p (by rw [he]; exact hz)
  exact hne (by rw [hp, map_zero])

variable [NoZeroDivisors A]

/-- An algebraic, nonzero element of the source divides a nonzero element
of the polynomial algebra. This proves that its specialization is nonzero. -/
theorem algebraic_ne_zero (σ : A →ₐ[k] B) (hi : AlgebraicIndependent k (σ ∘ x))
    {a : A} (ha : IsAlgebraic (adjoin k (range x)) a) (hne : a ≠ 0) : σ a ≠ 0 := by
  obtain ⟨r, hr, hdiv⟩ :=
    ha.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hne)
  have hn : (r : A) ≠ 0 := fun h ↦ hr (Subtype.ext h)
  have nr : σ (r : A) ≠ 0 := adjoin_ne_zero σ hi r.property hn
  obtain ⟨b, hb⟩ := hdiv
  change (r : A) = a * b at hb
  intro h
  exact nr (by rw [hb, map_mul, h, zero_mul])

/-- With a transcendence basis surviving specialization, all nonzero
residues survive at once. -/
theorem injective_of_basis [Nontrivial k] (σ : A →ₐ[k] B)
    (hx : IsTranscendenceBasis k x) (hi : AlgebraicIndependent k (σ ∘ x)) :
    Injective σ := by
  refine (injective_iff_map_eq_zero σ).mpr ?_
  intro a haz
  by_contra h
  exact algebraic_ne_zero σ hi (hx.isAlgebraic.1 a) h haz

/-- It suffices to know the upper bound on residue transcendence degree
and independence *after* specialization. -/
theorem injective_of_trdeg [Nontrivial k] [Finite ι] (σ : A →ₐ[k] B)
    (le : Cardinal.lift.{u'} (trdeg k A) ≤ Cardinal.lift.{v} (Cardinal.mk ι))
    (hi : AlgebraicIndependent k (σ ∘ x)) : Injective σ := by
  have hx : AlgebraicIndependent k x := hi.of_comp σ
  exact injective_of_basis σ (hx.isTranscendenceBasis_of_lift_trdeg_le_of_finite le) hi

end Specialize

section Leading

end Leading

section Tower

end Tower

end Weighted.Residue

end

section
/-!
# Finite-test transfer by a polynomial factor

Section 16, with multiplicative valuations. In the application v is the
Gauss valuation on the comparison chart, w is its specialization at the
numerical center, and both include the independent noise variables.
-/

namespace Weighted.Transfer

open Polynomial

variable {R Γ : Type*} [CommRing R] [LinearOrderedCommMonoidWithZero Γ]
  (v w : Valuation R Γ)

/-- The quotient in a division by a nonintegral root has all coefficients
in the open valuation ball, provided the dividend is integral. -/
theorem quotient_small {H : R} (hH : 1 < v H) (B : R[X])
    (hQ : ∀ i, v (((X - C H) * B).coeff i) ≤ 1) :
    ∀ i, v (B.coeff i) < 1 := by
  have step : ∀ z, v (H * z) ≤ 1 → v z < 1 := by
    intro z hz
    rw [v.map_mul] at hz
    exact lt_of_not_ge fun h ↦ (one_lt_mul_of_lt_of_le hH h).not_ge hz
  intro i
  induction i with
  | zero =>
    have h := hQ 0
    rw [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub, v.map_neg] at h
    exact step _ h
  | succ i ih =>
    have h := hQ (i + 1)
    rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul] at h
    apply step
    have t := v.map_sub_le ih.le h
    simpa only [sub_sub_cancel] using t

variable [Nontrivial Γ]

/-- Specialization detects integrality of a root even when the relation
is not monic. At least one coefficient of the relation must specialize
to a unit. This is the condition obtained from residue independence. -/
theorem root_integral (dom : ∀ z, w z ≤ v z) {H : R} (hw : w H ≤ 1)
    {Q : R[X]} (hr : Q.IsRoot H) (hq : ∀ i, v (Q.coeff i) ≤ 1)
    (hu : ∃ i, 1 ≤ w (Q.coeff i)) : v H ≤ 1 := by
  by_contra! hH
  obtain ⟨B, rfl⟩ := dvd_iff_isRoot.mpr hr
  have hs := quotient_small v hH B hq
  have hb (i : ℕ) : w (B.coeff i) < 1 := (dom _).trans_lt (hs i)
  obtain ⟨i, hi⟩ := hu
  have hmul : w (H * B.coeff i) < 1 := by
    rw [w.map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right hw zero_le' (hb i)
  rw [sub_mul, coeff_sub, coeff_C_mul] at hi
  have hX : w ((X * B).coeff i) < 1 := by
    cases i with
    | zero => rw [coeff_X_mul_zero, w.map_zero]; exact zero_lt_one
    | succ i => rw [coeff_X_mul]; exact hb i
  exact hi.not_gt ((w.map_sub _ _).trans_lt (max_lt hX hmul))

/-- Equality in the case where the normalized auxiliary test has
nonzero residue at the center. -/
theorem root_unit (dom : ∀ z, w z ≤ v z) {H : R} (hw : w H = 1)
    {Q : R[X]} (hr : Q.IsRoot H) (hq : ∀ i, v (Q.coeff i) ≤ 1)
    (hu : ∃ i, 1 ≤ w (Q.coeff i)) : v H = 1 :=
  le_antisymm (root_integral v w dom hw.le hr hq hu) (hw.ge.trans (dom H))

end Weighted.Transfer

end

/-!
# Preserving independent polynomial residues on an open chart

The r remaining source coordinates are X i. The coefficient domain S
contains the variables to be fixed. Starting with r independent polynomial
residues over S, the theorem constructs a single nonzero element of S.
Every specialization on which this element survives preserves independence.
As in Section 10, one polynomial equation for each X i suffices.
-/

noncomputable section

namespace Weighted.Chart

open MvPolynomial Set Algebra

variable {S F ι : Type} [CommRing S] [Field F]

/-- Specialize the coefficients of the polynomial subalgebra generated
by the tests. This does not presume injectivity of the specialization. -/
def mapTests (g : ι → MvPolynomial ι S) (φ : S →+* F) :
    adjoin S (range g) →+* adjoin F (range (map φ ∘ g)) :=
  ((map φ).comp (adjoin S (range g)).val.toRingHom).codRestrict _ (by
    intro a
    change map φ (a : MvPolynomial ι S) ∈ adjoin F (range (map φ ∘ g))
    have he : ∀ b ∈ adjoin S (range g), map φ b ∈ adjoin F (range (map φ ∘ g)) := by
      intro b hb
      induction hb using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact subset_adjoin ⟨i, rfl⟩
      | algebraMap s =>
        change map φ (C s) ∈ _
        rw [map_C]
        exact (adjoin F (range (map φ ∘ g))).algebraMap_mem (φ s)
      | add a b _ _ h k => rw [map_add]; exact add_mem h k
      | mul a b _ _ h k => rw [map_mul]; exact mul_mem h k
    exact he _ a.property)

/-- A nonzero polynomial coefficient survives on an open set. -/
theorem survive {a : MvPolynomial ι S} (h : a ≠ 0) :
    ∃ x : S, x ≠ 0 ∧ ∀ (φ : S →+* F), φ x ≠ 0 → map φ a ≠ 0 := by
  obtain ⟨d, hd⟩ := support_nonempty.mpr h
  refine ⟨coeff d a, mem_support_iff.mp hd, ?_⟩
  intro φ hφ he
  exact hφ (by rw [← coeff_map, he, coeff_zero])

/-- Preserve algebraicity of a single original coordinate. -/
theorem alg_open (g : ι → MvPolynomial ι S) (i : ι)
    (hi : IsAlgebraic (adjoin S (range g)) (X i : MvPolynomial ι S)) :
    ∃ a : S, a ≠ 0 ∧ ∀ (φ : S →+* F), φ a ≠ 0 →
      IsAlgebraic (adjoin F (range (map φ ∘ g))) (X i : MvPolynomial ι F) := by
  obtain ⟨p, hp, he⟩ := hi
  obtain ⟨j, hj⟩ := Polynomial.support_nonempty.mpr hp
  have hn : (p.coeff j : MvPolynomial ι S) ≠ 0 :=
    fun hz ↦ Polynomial.mem_support_iff.mp hj (Subtype.ext hz)
  obtain ⟨a, ha, hs⟩ := survive (F := F) hn
  refine ⟨a, ha, fun φ hφ ↦ ⟨p.map (mapTests g φ), ?_, ?_⟩⟩
  · intro h
    have hh := congrArg (fun b ↦ Polynomial.coeff b j) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hh
    exact hs φ hφ (congrArg Subtype.val hh)
  · let A := adjoin S (range g)
    let B := adjoin F (range (map φ ∘ g))
    have hroot : (p.map (algebraMap A (MvPolynomial ι S))).IsRoot (X i) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map]
      exact he
    have hsroot := hroot.map (f := map φ)
    rw [map_X, Polynomial.map_map] at hsroot
    have hc : (map φ).comp (algebraMap A (MvPolynomial ι S)) =
        (algebraMap B (MvPolynomial ι F)).comp (mapTests g φ) := by
      ext x
      rfl
    rw [hc, ← Polynomial.map_map, Polynomial.IsRoot.def, Polynomial.eval_map] at hsroot
    exact hsroot

variable [IsDomain S]

/-- Algebraicity of all the coordinates suffices for independence of an
equal-sized family. This is an equality of finite transcendence degrees. -/
theorem independent_of_alg [Finite ι] (g : ι → MvPolynomial ι S)
    (h : ∀ i, IsAlgebraic (adjoin S (range g)) (X i : MvPolynomial ι S)) :
    AlgebraicIndependent S g := by
  have ha : Algebra.IsAlgebraic (adjoin S (range g)) (MvPolynomial ι S) := by
    constructor
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      let b : adjoin S (range g) := ⟨C a, (adjoin S (range g)).algebraMap_mem a⟩
      exact isAlgebraic_algebraMap b
    | add _ _ hx hy => exact hx.add hy
    | mul_X _ i hx => exact hx.mul (h i)
  apply (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite S g ?_).1
  rw [trdeg_of_isDomain, Cardinal.lift_id]

/-- One nonzero element of the coefficient domain works for all
specializations and all algebraic independence tests simultaneously. -/
theorem independent_open [Fintype ι] (g : ι → MvPolynomial ι S)
    (hi : AlgebraicIndependent S g) :
    ∃ a : S, a ≠ 0 ∧ ∀ (φ : S →+* F), φ a ≠ 0 →
        AlgebraicIndependent F (map φ ∘ g) := by
  have hb : IsTranscendenceBasis S g := by
    apply hi.isTranscendenceBasis_of_trdeg_le_of_finite
    rw [trdeg_of_isDomain, Cardinal.lift_id]
  choose a ha hφ using fun i ↦ alg_open (F := F) g i (hb.isAlgebraic.1 (X i))
  refine ⟨∏ i, a i, Finset.prod_ne_zero_iff.mpr (fun i _ ↦ ha i), ?_⟩
  intro φ h
  rw [map_prod, Finset.prod_ne_zero_iff] at h
  exact independent_of_alg _ fun i ↦ hφ i φ (h i (Finset.mem_univ _))

end Weighted.Chart

end

/-!
# Moving a finite list of polynomial tests

A formal identity on the observation placeholders specializes on every
chart. The test coefficients are fixed scalars. Only their images, plus the
new observations, appear in the valuation inequalities. No monic equation
for the auxiliary polynomial is assumed.
-/

noncomputable section

namespace Weighted.Transfer

open MvPolynomial

variable {S A R Γ σ : Type*} [CommRing S] [CommRing A] [CommRing R]
    [LinearOrderedCommMonoidWithZero Γ] (v w : Valuation R Γ)

/-- Evaluating an integral polynomial on integral coordinates preserves
integrality. The coefficient homomorphism need not be injective. -/
theorem eval_integral (ι : S →+* R) (G : σ → R) (hG : ∀ j, v (G j) ≤ 1)
    (P : MvPolynomial σ S) (hp : ∀ d, v (ι (coeff d P)) ≤ 1) :
    v (eval₂Hom ι G P) ≤ 1 := by
  change v (eval₂ ι G P) ≤ 1
  rw [eval₂_eq]
  apply v.map_sum_le
  intro d _
  rw [v.map_mul, map_prod]
  apply mul_le_one₀ (hp d) zero_le'
  apply Finset.prod_le_one (fun _ _ ↦ zero_le')
  intro i _
  rw [v.map_pow]
  exact pow_le_one₀ zero_le' (hG i)

/-- An exact polynomial identity at the placeholder level can be used
at the comparison chart φ. -/
theorem specialize_relation (ι : S →+* A) (φ : A →+* R) (G : σ → A)
    {Q : Polynomial (MvPolynomial σ S)} {H : A}
    (hQ : (Q.map (eval₂Hom ι G)).IsRoot H) :
    (Q.map (eval₂Hom (φ.comp ι) (φ ∘ G))).IsRoot (φ H) := by
  have h : φ.comp (eval₂Hom ι G) = eval₂Hom (φ.comp ι) (φ ∘ G) := by
    ext <;> simp
  rw [← h, ← Polynomial.map_map]
  exact hQ.map

variable [Nontrivial Γ]

/-- The transfer lemma, with the hypotheses in the form used by chart
search. The last two arguments are the two guards imposed at the center. -/
theorem transfer_test (dom : ∀ z, w z ≤ v z)
    (ι : S →+* A) (φ : A →+* R) (G : σ → A)
    {Q : Polynomial (MvPolynomial σ S)} {H : A}
    (hQ : (Q.map (eval₂Hom ι G)).IsRoot H)
    (hq : ∀ i d, v (φ (ι (coeff d (Q.coeff i)))) ≤ 1)
    (hG : ∀ j, v (φ (G j)) ≤ 1)
    (hw : w (φ H) = 1)
    (hu : ∃ i, 1 ≤ w (φ (eval₂Hom ι G (Q.coeff i)))) :
    v (φ H) = 1 := by
  refine root_unit v w dom hw (specialize_relation ι φ G hQ) ?_ ?_
  · intro i
    rw [Polynomial.coeff_map]
    exact eval_integral v _ _ hG _ (hq i)
  · obtain ⟨i, hi⟩ := hu
    refine ⟨i, ?_⟩
    rw [Polynomial.coeff_map]
    have he : φ.comp (eval₂Hom ι G) = eval₂Hom (φ.comp ι) (φ ∘ G) := by
      ext <;> simp
    rw [← he]
    exact hi

section Existence

end Existence

end Weighted.Transfer

end

/-!
# Sparse coordinate projections

For an arbitrary subalgebra of a polynomial ring on finitely many
coordinates, specializing all but trdeg many coordinates is injective on
that subalgebra on a nonempty open set. No bound on generators is used.
The complement is selected among the original variables.
-/

noncomputable section

namespace Weighted.Chart

open Algebra MvPolynomial Set

variable {k U : Type} [Field k] [Finite U]

/-- Choose a transcendence basis over the subalgebra among coordinate
variables. The number of coordinates outside the basis is exact. -/
theorem complement (A : Subalgebra k (MvPolynomial U k)) :
    ∃ v : Set U, AlgebraicIndependent A (fun x : v ↦ (X x.val : MvPolynomial U k)) ∧
      trdeg k A = Cardinal.mk (↥vᶜ) := by
  classical
  let S := range (X : U → MvPolynomial U k)
  have hall : (adjoin A S).restrictScalars k = ⊤ := by
    rw [Subalgebra.restrictScalars_adjoin, show adjoin k S = ⊤ from adjoin_range_X, sup_top_eq]
  haveI : Algebra.IsAlgebraic (adjoin A S) (MvPolynomial U k) := by
    constructor
    intro p
    have h : p ∈ (adjoin A S).restrictScalars k := by rw [hall]; trivial
    exact isAlgebraic_algebraMap (⟨p, h⟩ : adjoin A S)
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := A) S
  let v : Set U := X ⁻¹' t
  let x := fun i : v ↦ (X i.val : MvPolynomial U k)
  have inj : Function.Injective x := X_injective.comp Subtype.val_injective
  have hv : IsTranscendenceBasis A x := by
    rw [← isTranscendenceBasis_subtype_range inj]
    have h : range x = t := by
      change range ((X : U → MvPolynomial U k) ∘ (Subtype.val : v → U)) = t
      rw [range_comp, Subtype.range_val, image_preimage_eq_of_subset ht]
    rw [h]
    exact hb
  refine ⟨v,hv.1,?_⟩
  have hh := trdeg_add_eq k A (A := MvPolynomial U k)
  rw [← hv.cardinalMk_eq_trdeg, trdeg_of_isDomain, Cardinal.lift_id] at hh
  have hs := Cardinal.mk_congr (Equiv.sumCompl (fun a ↦ a ∈ v))
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id] at hs
  change Cardinal.mk (↥v) + Cardinal.mk (↥vᶜ) = Cardinal.mk U at hs
  have h1 : trdeg k A < Cardinal.aleph0 :=
    (le_self_add.trans_eq hh).trans_lt (Cardinal.lt_aleph0_of_finite _)
  have h2 := Cardinal.lt_aleph0_of_finite (↥vᶜ)
  have h3 := Cardinal.lt_aleph0_of_finite (↥v)
  have he := congrArg Cardinal.toNat (hh.trans hs.symm)
  rw [Cardinal.toNat_add h1 h3, Cardinal.toNat_add h3 h2] at he
  rw [← Cardinal.toNat_inj_of_lt_aleph0 h1 h2]
  omega

omit [Finite U] in
/-- Split the ambient variables into free variables and coefficients. -/
def parts (v : Set U) : (↥vᶜ) ⊕ (↥v) ≃ U := by
  classical
  exact (Equiv.sumComm _ _).trans (Equiv.sumCompl (fun a ↦ a ∈ v))

def split (k : Type) [Field k] (v : Set U) :
    MvPolynomial U k ≃ₐ[k] MvPolynomial (↥vᶜ) (MvPolynomial v k) :=
  (renameEquiv k (parts v).symm).trans (sumAlgEquiv k _ _)

omit [Finite U] in
@[simp] theorem split_free (v : Set U) (i : ↥vᶜ) : split k v (X i.val) = X i := by
  change split k v (X (parts v (.inl i))) = _
  simp [split]

omit [Finite U] in
@[simp] theorem split_fixed (v : Set U) (i : v) : split k v (X i.val) = C (X i) := by
  change split k v (X (parts v (.inr i))) = _
  simp [split]

omit [Finite U] in
/-- Joint independence is independence over the variables being fixed. -/
theorem independent_split {A : Subalgebra k (MvPolynomial U k)}
    {v : Set U} (hx : AlgebraicIndependent A (fun x : v ↦ (X x.val : MvPolynomial U k)))
    {g : (↥vᶜ) → A} (hg : AlgebraicIndependent k g) :
    AlgebraicIndependent (MvPolynomial v k) (split k v ∘ A.val ∘ g) := by
  let x : v → MvPolynomial U k := fun i ↦ X i.val
  let h := A.val ∘ g
  let f := Sum.elim h x
  have hi : AlgebraicIndependent k f := by
    have he : f = Sum.elim x (algebraMap A (MvPolynomial U k) ∘ g) ∘
        (Equiv.sumComm _ _) := by
      funext i
      cases i <;> rfl
    rw [he]
    exact (hg.sumElim_comp hx).comp _ (Equiv.injective _)
  let e := sumAlgEquiv k (↥vᶜ) (↥v)
  let m := aeval (R := MvPolynomial v k) (split k v ∘ h)
  have he : (m.restrictScalars k).comp e.toAlgHom =
      (split k v).toAlgHom.comp (aeval f) := by
    apply algHom_ext
    rintro (i|i)
    · simp [m,e,f]
    · simp [m,e,f,x]
  rw [algebraicIndependent_iff]
  intro p hp
  obtain ⟨t,rfl⟩ := e.surjective p
  have hz : ((m.restrictScalars k).comp e.toAlgHom) t = 0 := hp
  rw [he, AlgHom.comp_apply] at hz
  have ht := hi.eq_zero_of_aeval_eq_zero _ ((map_eq_zero_iff (split k v).toAlgHom (split k v).injective).mp hz)
  rw [ht, map_zero]

def project (v : Set U) (x : v → k) :
    MvPolynomial U k →ₐ[k] MvPolynomial (↥vᶜ) k :=
  (mapAlgHom (aeval x)).comp (split k v).toAlgHom

omit [Finite U] in
@[simp] theorem project_free (v : Set U) (x : v → k) (i : ↥vᶜ) :
    project v x (X i.val) = X i := by simp [project]

omit [Finite U] in
@[simp] theorem project_fixed (v : Set U) (x : v → k) (i : v) :
    project v x (X i.val) = C (x i) := by simp [project]

/-- A common nonempty principal open set preserves an entire subalgebra,
leaving precisely its transcendence degree in free coordinates. -/
theorem sparse_open (A : Subalgebra k (MvPolynomial U k)) :
    ∃ v : Set U, trdeg k A = Cardinal.mk (↥vᶜ) ∧
      ∃ a : MvPolynomial v k, a ≠ 0 ∧ ∀ x : v → k, aeval x a ≠ 0 →
        Function.Injective ((project v x).comp A.val) := by
  classical
  obtain ⟨v,hv,hd⟩ := complement A
  obtain ⟨B,hB⟩ := exists_isTranscendenceBasis k A
  obtain ⟨e⟩ := Cardinal.eq.mp (hB.cardinalMk_eq_trdeg.trans hd).symm
  let g : (↥vᶜ) → A := Subtype.val ∘ e
  letI := Fintype.ofFinite (↥vᶜ)
  have hi := independent_split hv (g := g) (hB.1.comp e e.injective)
  obtain ⟨a,ha,hopen⟩ := independent_open (F := k) _ hi
  refine ⟨v,hd,a,ha,fun x hx ↦ ?_⟩
  apply Weighted.Residue.injective_of_trdeg (x := g)
  · simpa only [Cardinal.lift_id] using hd.le
  · exact hopen (aeval x).toRingHom hx

end Weighted.Chart

end

/-!
# A degree-box bound over the original field

Keep the transcendence basis of coordinate variables formal, treating
those variables as coefficients. No passage to an infinite field is
needed for the dimension count.
-/

noncomputable section
namespace Weighted.Chart
open Algebra MvPolynomial

variable {k U I : Type} [Field k]

theorem split_degree (v : Set U) (i : ↥vᶜ) (p : MvPolynomial U k) :
    degreeOf i (split k v p) ≤ degreeOf i.val p := by
  classical
  let y := fun j : U ↦ split k v (X j)
  have he : (split k v).toAlgHom = aeval y := aeval_unique _
  change degreeOf i ((split k v).toAlgHom p) ≤ _
  rw [he]
  have h (j : U) : degreeOf i (y j) ≤ if j = i.val then 1 else 0 := by
    by_cases hj : j ∈ v
    · have e : y j = C (X (⟨j,hj⟩ : v)) := split_fixed v ⟨j,hj⟩
      simp [e]
    · have e : y j = X (⟨j,hj⟩ : ↥vᶜ) := split_free v ⟨j,hj⟩
      rw [e,degreeOf_X]
      simp [Subtype.ext_iff,eq_comm]
  conv_lhs => rw [as_sum p]
  rw [map_sum]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le_iff.mpr ?_)
  intro a ha
  rw [aeval_monomial, IsScalarTower.algebraMap_apply k (MvPolynomial v k),
    MvPolynomial.algebraMap_eq (R := MvPolynomial v k)]
  apply (degreeOf_C_mul_le _ _ _).trans
  unfold Finsupp.prod
  apply (degreeOf_prod_le _ _ _).trans
  have hv : a i.val ≤ degreeOf i.val p := degreeOf_le_iff.mp le_rfl a ha
  refine le_trans (Finset.sum_le_sum fun j _ ↦
    (degreeOf_pow_le i (y j) (a j)).trans (Nat.mul_le_mul_left _ (h j))) ?_
  simp [mul_ite, Finset.sum_ite_eq', Finsupp.mem_support_iff]
  split <;> omega

theorem split_scalar (A : Subalgebra k (MvPolynomial U k)) (v : Set U) (p : MvPolynomial v k) :
    split k v (aeval (R := A) (fun i : v ↦ (X i.val : MvPolynomial U k))
      (map (algebraMap k A) p)) = C p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [map_C,aeval_C]
    change split k v (C a) = _
    simp [split]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,map_add]
  | mul_X x i hx =>
    rw [map_mul,map_X,map_mul,aeval_X,map_mul,hx,split_fixed,map_mul]

theorem split_linear [Fintype I] (A : Subalgebra k (MvPolynomial U k)) (v : Set U)
    (hx : AlgebraicIndependent A (fun i : v ↦ (X i.val : MvPolynomial U k)))
    (g : I → MvPolynomial U k) (hg : ∀ i, g i ∈ A) (hi : LinearIndependent k g) :
    LinearIndependent (MvPolynomial v k) (split k v ∘ g) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let f : I → A := fun j ↦ ⟨g j, hg j⟩
  let P := ∑ j, C (f j) * map (algebraMap k A) (c j)
  have hP : P = 0 := by
    apply hx.eq_zero_of_aeval_eq_zero P
    apply (split k v).injective
    unfold P
    rw [map_sum,map_sum,map_zero]
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hc
    rw [map_mul,aeval_C,map_mul,split_scalar,mul_comm,smul_eq_C_mul]
    rfl
  apply MvPolynomial.ext
  intro a
  rw [coeff_zero]
  apply Fintype.linearIndependent_iff.mp hi (fun j ↦ coeff a (c j)) _ i
  have h := congrArg (coeff a) hP
  unfold P at h
  rw [coeff_sum,coeff_zero] at h
  have he := congrArg A.val h
  rw [map_sum,map_zero] at he
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) he
  rw [coeff_C_mul,coeff_map,map_mul,mul_comm,Algebra.smul_def]
  rfl

end Weighted.Chart

end

/-!
# Degree-bounded certification of the residue transcendence degree

A family of h linearly independent elements with individual degree ≤ D
in a subalgebra of transcendence degree b has h ≤ (1+D)^b. This count on
a sparse projection gives a single explicit test degree. The valuation
argument providing the h independent residues is separate.
-/

noncomputable section

namespace Weighted.Chart

open Algebra MvPolynomial Module

variable {k U I : Type} [Field k]

theorem count_box {k : Type} [CommRing k] [Nontrivial k] [Fintype U] [Fintype I] (g : I → MvPolynomial U k)
    (hi : LinearIndependent k g) (D : ℕ) (hd : ∀ i j, degreeOf j (g i) ≤ D) :
    Fintype.card I ≤ (D+1)^Fintype.card U := by
  let S := restrictDegree U k D
  let t : I → S := fun i ↦ ⟨g i, (mem_restrictDegree U _ D).mpr
    (fun m hm j ↦ degreeOf_le_iff.mp (hd i j) m hm)⟩
  have ht : LinearIndependent k t := LinearIndependent.of_comp S.subtype hi
  rw [← Weighted.Count.finrank_box k U D]
  exact ht.fintype_card_le_finrank

/-- The bound concerns vector-space dimension inside a subalgebra and
holds independently of the number of original variables. -/
theorem volume [Finite U] [Fintype I]
    (A : Subalgebra k (MvPolynomial U k)) (g : I → MvPolynomial U k)
    (hg : ∀ i, g i ∈ A) (hi : LinearIndependent k g)
    (D : ℕ) (hd : ∀ i j, degreeOf j (g i) ≤ D) :
    Fintype.card I ≤ (D+1)^(trdeg k A).toNat := by
  classical
  obtain ⟨v,hv,ht⟩ := complement A
  letI := Fintype.ofFinite (↥vᶜ)
  rw [ht, Cardinal.mk_fintype, Cardinal.toNat_natCast]
  exact count_box _ (split_linear A v hv g hg hi) D
    (fun i j ↦ (split_degree v j (g i)).trans (hd i j.val))

def testDegree (r d : ℕ) := r.factorial * d^(r-1)

/-- The explicit threshold B = r! d^(r-1) beats the degree box in
r−1 variables. This also covers r=1 and d=1. -/
theorem beats_box {r d B : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) (hb : testDegree r d ≤ B) :
    (d*B+1)^(r-1) < (B+r).choose r := by
  apply Nat.lt_of_mul_lt_mul_left (a := r.factorial)
  rw [← Nat.ascFactorial_eq_factorial_mul_choose]
  apply lt_of_lt_of_le _ (Nat.pow_succ_le_ascFactorial (B+1) r)
  have aux : d*B+1 ≤ d*(B+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left aux _))
  rw [Nat.mul_pow, ← Nat.mul_assoc, Nat.mul_comm (r.factorial * _)]
  have hh : (B+1)^r = (B+1)^(r-1) * (B+1) := by
    rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hr]
  rw [hh]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le hb) (Nat.pow_pos (Nat.succ_pos _))

/-- Full residue transcendence degree follows from a normalized basis
through degree B and the upper bound from lifting. -/
theorem trdeg_box [Finite U] [Fintype I] {r d B : ℕ}
    (hr : 1 ≤ r) (hd : 1 ≤ d) (hb : testDegree r d ≤ B)
    (A : Subalgebra k (MvPolynomial U k)) (hu : trdeg k A ≤ r)
    (g : I → MvPolynomial U k) (hg : ∀ i, g i ∈ A)
    (hi : LinearIndependent k g) (hdeg : ∀ i j, degreeOf j (g i) ≤ d*B)
    (hc : Fintype.card I = (B+r).choose r) : trdeg k A = r := by
  have h := volume A g hg hi _ hdeg
  rw [hc] at h
  have pos := (beats_box hr hd hb).trans_le h
  refine hu.antisymm (le_of_not_gt fun hlt ↦ ?_)
  have hle : (trdeg k A).toNat ≤ r-1 := by
    have hl := Cardinal.toNat_lt_toNat hlt Cardinal.natCast_lt_aleph0
    rw [Cardinal.toNat_natCast] at hl
    omega
  exact pos.not_ge (Nat.pow_le_pow_right (Nat.succ_pos _) hle)

end Weighted.Chart

end
