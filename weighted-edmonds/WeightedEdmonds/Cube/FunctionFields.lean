import Mathlib.RingTheory.Valuation.ExtendToLocalization
import WeightedEdmonds.Cube.Samples
import WeightedEdmonds.Valuation.Ramsey

/-!
# From sparse charts to global equality, with a concrete cube argument

The companion module WGlobal supplies the nested induction from the
decreasing-precision selection argument. Here its predicate OK is
instantiated by order bounds on explicit local coefficient tables.
Restriction and the cube step are proved. The assumptions remaining
for search are sparse domination, propagation at nonexceptional samples,
and availability of the local chart and matrix certificates at dominating
points.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Table Minor Weighted.Falling

structure Problem (Ω L Γ : Type) [LinearOrder Ω] [Field L] [LinearOrder Γ] where
  n : ℕ
  b : Ω → L
  p : MvPolynomial Ω L
  hp : Bounded n p
  O : Subring L
  ν : L → Γ
  hν : Compares O.subtype ν
  scale : ℕ → L
  degree : ℕ → ℕ
  reference : Finset Ω → Finset Ω

namespace Problem

variable {Ω L Γ : Type} [LinearOrder Ω] [Field L] [LinearOrder Γ]
    (X : Problem Ω L Γ)

/-- A value test on the entire requested coefficient box and its raw
coordinates. The index zero is the sentinel before the first sample. -/
def OK (A R : Finset Ω) (q : ℕ) : Prop :=
  0 < q → ∀ (a : L) (f : MvPolynomial (Rows A X.n ⊕ A) L),
    f.totalDegree ≤ X.degree A.card →
    On A (X.reference A) X.n X.b X.p (X.scale q) f X.ν a →
    On A R X.n X.b X.p (X.scale q) f X.ν a

theorem restrict (A R S : Finset Ω) (q : ℕ) (h : S ⊆ R)
    (hr : X.OK A R q) : X.OK A S q :=
  fun pos a f hf href => restrict_on A R S X.n X.b X.p (X.scale q) f X.hν a h
    (hr pos a f hf href)

theorem cube (A T R : Finset Ω) (q : ℕ) (ha : A ⊆ R) (ht : T ⊆ R)
    (c : Frame A T R X.n X.b X.p (X.scale q) (X.degree A.card) X.ν)
    (hfaces : ∀ i ∈ T \ A, X.OK A (R.erase i) q) : X.OK A R q :=
  fun pos a f hf href => c.on_full X.hp X.hν ha ht a f hf
    (fun i hi => hfaces i hi pos a f hf href)

variable {α : Type*} {D : Schema α} [DecidableEq α] [DecidableRel D.r]
    (S : Samples D Ω) (B : ℕ)

/-- The remaining interfaces from score search, threshold propagation
and the finite collection of chart conditions. -/
structure Ready : Prop where
  sparse : ∀ A R q, A.card ≤ D.k D.depth → R.card ≤ B → q ≤ S.P → X.OK A R q
  advance : ∀ j < D.depth, ∀ (T R : Finset Ω) q,
    T.card = D.k (j+1) → q+1 ≤ S.P → ¬ S.Bad T j (q+1) → X.OK T R q →
    (∀ Q ⊆ T, Q.card ≤ D.k j → X.OK Q R (q+1)) → X.OK T R (q+1)
  certificates : ∀ j < D.depth, ∀ (A T R : Finset Ω) q,
    A ⊆ R → T ⊆ R → A.card ≤ D.k j → T.card = D.k (j+1) → 0 < q → q ≤ S.P →
    X.OK T (R \ (T \ A)) q →
      Nonempty (Frame A T R X.n X.b X.p (X.scale q) (X.degree A.card) X.ν)

def comparison (h : X.Ready S B) : Comparison S B where
  OK := X.OK
  start := fun _ _ h => (Nat.lt_irrefl 0 h).elim
  sparse := h.sparse
  restrict := X.restrict
  advance := h.advance
  cube := by
    intro j hj A T R q ha ht hA hT hq hq' hT' hfaces
    obtain ⟨c⟩ := h.certificates j hj A T R q ha ht hA hT hq hq' hT'
    exact X.cube A T R q ha ht c hfaces

variable (h : X.Ready S B)
    (zeroMenu : ∀ n, (0,∅) ∈ D.menu n) (large : D.cutoff ≤ B)
    (grow : ∀ j, D.k j + D.k j < D.k (j+1))

include h zeroMenu large grow in
theorem global (A R : Finset Ω) (q : ℕ) (hq : q ≤ S.P)
    (ha : A ⊆ R) (hsize : A.card ≤ D.k 0) : X.OK A R q :=
  (X.comparison S B h).global_ok zeroMenu large grow R A q hq ha hsize

end Problem

end WeightedCube.Carrier

end

/-!
# Exact equality of noisy test values on the concrete row model

The two-block orientation used for carrier bounds is equivalent to
the polynomial convention of WNoisy. Combining that identity with
the supplied order-preserving row embeddings and the companion sample
construction gives equality in the actual multiplicative Gauss norm.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Table Weighted.Gauss Weighted.Falling

variable {Ω L Γ U I : Type} [Field L] [LinearOrderedCommGroupWithZero Γ]
    (u : Valuation L Γ)

theorem noisy_to_iterated (Y : I → MvPolynomial U L) (s : L) (f : MvPolynomial I L) :
    Table.swap (sumAlgEquiv L U I (aeval (noisy Y s) f)) = noisyTest s Y f := by
  have he (p : MvPolynomial U L) :
      sumAlgEquiv L U I (rename Sum.inl p) = MvPolynomial.map C p :=
    DFunLike.congr_fun (sumAlgEquiv_comp_rename_inl L U I) p
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C,MvPolynomial.algebraMap_eq,noisyTest,eval₂Hom_C,RingHom.comp_apply]
    have hc : sumAlgEquiv L U I (C a) = C (C a) := by simp
    rw [hc,swap_C,map_C]
  | add f g hf hg => rw [map_add,map_add,map_add,map_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,map_mul,map_mul,hf,aeval_X,noisy,map_add,he,map_mul]
    have hc : sumAlgEquiv L U I (C s) = C (C s) := by simp
    have hx : sumAlgEquiv L U I (X (.inr i)) = C (X i) := by simp
    rw [hc,hx,map_add,map_mul,swap_outer,swap_C,swap_C,map_C,map_X,
      noisyTest,eval₂Hom_X']

theorem noisy_bound (Y : I → MvPolynomial U L) (s : L) (f : MvPolynomial I L) (a : L) :
    norm u (aeval (noisy Y s) f) ≤ u a ↔
      ∀ d e, u (coeff e (coeff d (noisyTest s Y f))) ≤ u a := by
  rw [split_le,← noisy_to_iterated]
  simp only [norm_le_iff,swap_coeff]
  exact forall_comm

end WeightedCube.Carrier

end

/-!
# Degree control and specialization on the full chart

Every displacement variable has the original individual-degree bound
in each observed coefficient. The raw entries have degree at most one.
The sparse chart is obtained by an integral coordinate substitution from
the chart on all labels, as required by the nested-test criterion.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Table Weighted.Gauss

variable {Ω L Γ : Type} [Field L] [DecidableEq Ω] [LinearOrderedCommGroupWithZero Γ]
    (u : Valuation L Γ) (A R : Finset Ω) (n : ℕ) (b : Ω → L) (p : MvPolynomial Ω L)

theorem swap_joint (h : Bounded n p) :
    Bounded n (Table.swap (joint (active A) (active R) b p)) := by
  have he := Table.switch (active A) some (active R) b p
  have hres (q : MvPolynomial Ω (MvPolynomial Ω L)) : Table.restrict some q = q := by
    induction q using MvPolynomial.induction_on with
    | C x => rw [Table.restrict,eval₂Hom_C]
    | add q z hq hz => rw [map_add,hq,hz]
    | mul_X q i hq => rw [map_mul,hq,Table.restrict,eval₂Hom_X']; rfl
  rw [hres] at he
  rw [he]
  exact (h.map C).local _ (active_distinct R) _

theorem sample_degree (hn : 1 ≤ n) (h : Bounded n p)
    (i : Ω) (j : Rows A n ⊕ A) : degreeOf i (samples A R n b p j) ≤ n := by
  cases j with
  | inr a =>
    change degreeOf i (point (active R) b a.val) ≤ n
    apply (point_degree _ _ _ _).trans
    split <;> omega
  | inl a =>
    change degreeOf i (coeff (exponent A n a) (joint (active A) (active R) b p)) ≤ n
    apply degreeOf_le_iff.mpr
    intro e he
    have hm : e ∈ (Table.swap (joint (active A) (active R) b p)).support := by
      apply mem_support_iff.mpr
      intro hz
      have hnz := mem_support_iff.mp he
      rw [← swap_coeff,hz,coeff_zero] at hnz
      exact hnz rfl
    exact (monomial_le_degreeOf i hm).trans (swap_joint A R n b p h i)

def limit (i : Ω) : MvPolynomial Ω u.integer := if i ∈ R then X i else 0

theorem sub_limit (z : MvPolynomial Ω L) : sub (limit u R) z = Table.restrict (active R) z := by
  induction z using MvPolynomial.induction_on with
  | C x => rw [sub_C,Table.restrict,eval₂Hom_C]
  | add z y hz hy => rw [map_add,map_add,hz,hy]
  | mul_X z i hz =>
    rw [map_mul,map_mul,hz,keep_X,sub,aeval_X,Function.comp_apply,limit]
    split <;> simp [inc]

theorem nested_samples [Fintype Ω] :
    sub (limit u R) ∘ samples A Finset.univ n b p = samples A R n b p := by
  have he : (sub (limit u R) : MvPolynomial Ω L → MvPolynomial Ω L) =
      Table.restrict (active R) := funext (sub_limit u R)
  rw [he]
  exact restrict_samples A Finset.univ R n b p (Finset.subset_univ _)

end WeightedCube.Carrier

end

/-!
# The rational function field with the Gauss valuation

The coefficient norm extends to fractions, independently of discreteness.
Every value is attained on a scalar from the old field. Integral rational
functions admit integral numerators and denominators with primitive
denominator.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Vars

open MvPolynomial Weighted.Gauss

variable {K Γ k : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} (r : Data u k) (U : Type)

abbrev RF (U K : Type) [Field K] := FractionRing (MvPolynomial U K)

def incl : MvPolynomial U K →+* RF U K := algebraMap _ _

def const : K →+* RF U K := (incl U).comp C

theorem incl_injective : Function.Injective (incl U (K := K)) :=
  IsFractionRing.injective _ _

theorem nonzero : nonZeroDivisors (MvPolynomial U K) ≤ (r.val U).supp.primeCompl := by
  intro p hp
  exact (positive u (nonZeroDivisors.ne_zero hp)).ne'

def extVal : Valuation (RF U K) Γ :=
  (r.val U).extendToLocalization (nonzero r U) _

@[simp] theorem map_incl (p : MvPolynomial U K) : extVal r U (incl U p) = norm u p :=
  (r.val U).extendToLocalization_apply_map_apply (nonzero r U) (RF U K) p

@[simp] theorem map_const (a : K) : extVal r U (const U a) = u a := by
  rw [const,RingHom.comp_apply,map_incl,norm_C]

theorem ratio (x : RF U K) : ∃ p q : MvPolynomial U K,
    q ≠ 0 ∧ incl U p / incl U q = x := by
  obtain ⟨p,q,hq,h⟩ := IsFractionRing.div_surjective (A := MvPolynomial U K) x
  exact ⟨p,q,nonZeroDivisors.ne_zero hq,h⟩

theorem value_scalar (x : RF U K) : ∃ a : K, extVal r U x = u a := by
  obtain ⟨p,q,_,rfl⟩ := ratio U x
  obtain ⟨d,hd⟩ := attains u p
  obtain ⟨e,he⟩ := attains u q
  exact ⟨coeff d p / coeff e q,by rw [Valuation.map_div,map_incl,map_incl,u.map_div,hd,he]⟩

theorem integral_ratio (x : (extVal r U).integer) :
    ∃ p q : MvPolynomial U u.integer, norm u (MvPolynomial.map u.integer.subtype q) = 1 ∧
      ↑x * incl U (MvPolynomial.map u.integer.subtype q) =
        incl U (MvPolynomial.map u.integer.subtype p) := by
  obtain ⟨p,q,hq,hx⟩ := ratio U x.val
  have hq' := (map_ne_zero_iff (incl U) (incl_injective U)).mpr hq
  have he := (eq_div_iff hq').mp hx.symm
  obtain ⟨c,_,hc⟩ := normalized u hq
  have hh : x.val * incl U (C c * q) = incl U (C c * p) := by
    rw [map_mul,map_mul,← he,mul_left_comm]
  have hp : norm u (C c * p) ≤ 1 := by
    rw [← map_incl r U,← hh,map_mul,map_incl,hc,mul_one]
    exact x.property
  obtain ⟨a,ha⟩ := lift hp
  obtain ⟨b,hb⟩ := lift hc.le
  exact ⟨a,b,by rw [hb,hc],by rw [ha,hb,hh]⟩

end WeightedCube.Vars

end

/-!
# Interfaces for the last interval and for the sparse search

A positive sample means exactly one-sided domination of the bounded
scalar tests. On a nested pair this is equivalent to equality of the
minor score. The local search can use one finest-scale score on the
union of the reference and the requested free set.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Module Weighted.Gauss Weighted.Falling

variable {Ω L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ]
    [LinearOrder Ω] (u : Valuation L Γ) (X : Problem Ω L Γᵒᵈ)
    (hu : X.ν = Valued.ord u)
    (A R S : Finset Ω) (q : ℕ)

def testTuple (S : Finset Ω) := samples A S X.n X.b X.p

theorem nested_of_subset (h : R ⊆ S) :
    sub (limit u R) ∘ testTuple X A S = testTuple X A R := by
  have he : (sub (limit u R) : MvPolynomial Ω L → MvPolynomial Ω L) =
      Table.restrict (active R) := funext (sub_limit u R)
  rw [he]
  exact restrict_samples A S R X.n X.b X.p h

include hu in
theorem ok_iff (hq : 0 < q) :
    X.OK A R q ↔ ∀ f : MvPolynomial (Rows A X.n ⊕ A) L, f.totalDegree ≤ X.degree A.card →
      norm u (aeval (noisy (testTuple X A R) (X.scale q)) f) ≤
      norm u (aeval (noisy (testTuple X A (X.reference A)) (X.scale q)) f) := by
  unfold Problem.OK
  rw [hu]
  constructor
  · intro h f hf
    obtain ⟨i,he⟩ := attains u (aeval (noisy (testTuple X A (X.reference A)) (X.scale q)) f)
    rw [he]
    apply (noisy_bound u _ _ _ _).mpr
    apply h hq _ f hf
    exact (noisy_bound u _ _ _ _).mp he.le
  · intro h _ c f hf h₀
    exact (noisy_bound u _ _ _ _).mp ((h f hf).trans ((noisy_bound u _ _ _ _).mpr h₀))

variable {J : Type} [Fintype J] [DecidableEq J]
    (b : Basis J L (restrictTotalDegree (Rows A X.n ⊕ A) L (X.degree A.card)))

include hu in
theorem ok_iff_score (hq : 0 < q) (hs : X.scale q ≠ 0) (hin : X.reference A ⊆ R) :
    X.OK A R q ↔
    measure u b (noisy (testTuple X A R) (X.scale q)) =
      measure u b (noisy (testTuple X A (X.reference A)) (X.scale q)) := by
  let Y := testTuple X A R
  let δ := limit u (X.reference A)
  have hn : sub δ ∘ Y = testTuple X A (X.reference A) := nested_of_subset u X A _ _ hin
  rw [ok_iff u X hu A R q hq,← hn,measure_eq_iff _ _ _ _ (independent_noise _ hs)
    (independent_noise _ hs) (fun f _ ↦ noisy_le Y δ _ f)]
  constructor
  · exact fun h f hf => (noisy_le Y δ _ f).antisymm (h f ((mem_restrictTotalDegree _ _ _).mp hf))
  · exact fun h f hf => (h f ((mem_restrictTotalDegree _ _ _).mpr hf)).ge

variable [Fintype Ω] {k₀ : Type} [Field k₀] (r : Data u k₀)

variable {d s : ℕ} {C₀ k : ℕ → ℕ} (hk : Monotone k)
    (W : Weighted.Falling.Rows.Data d s Ω C₀) (B : ℕ)
    (h : X.Ready (Weighted.Falling.Rows.sample hk W) B)
    (large : (Weighted.Falling.Rows.model d s k C₀ hk).cutoff ≤ B)
    (grow : ∀ j, k j + k j < k (j+1))

include hu h large grow in
theorem sample_score (hpos : 0 < q) (hq : q ≤ W.P) (ha : A.card ≤ k 0)
    (hs : X.scale q ≠ 0) :
    measure u b (noisy (testTuple X A Finset.univ) (X.scale q)) =
      measure u b (noisy (testTuple X A (X.reference A)) (X.scale q)) := by
  apply (ok_iff_score u X hu A Finset.univ q b hpos hs (Finset.subset_univ _)).mp
  exact X.global _ B h (Weighted.Falling.Rows.empty_in_menu hk d s C₀)
    large grow A _ q hq (Finset.subset_univ _) ha

end WeightedCube.Carrier

end

/-!
# Polynomial parametrization of a reference tuple

The parameter values may be arbitrary rational functions of the free
variables. The comparison argument uses only the number of parameters,
the degrees of the coordinate maps and the strict dimension inequality.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Vars

open MvPolynomial

structure Presentation {U I K : Type} [Field K] (Y : I → MvPolynomial U K) (d R : ℕ) where
  Ξ : Type
  [finite : Fintype Ξ]
  g : I → MvPolynomial Ξ K
  a : Ξ → RF (U ⊕ I) K
  degree : ∀ i, (g i).totalDegree ≤ d
  value : ∀ i, eval₂Hom (const _) a (g i) = incl _ (rename Sum.inl (Y i))
  count : (Fintype.card Ξ + d * (R+1)).choose (d * (R+1)) < 2 ^ (R+1)

end WeightedCube.Vars

end

/-!
# Reduction of integral rational functions

Present an integral fraction by a primitive denominator. Cross
multiplication makes the quotient of the reductions independent of the
presentation, and the construction respects both addition and product.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Vars

open MvPolynomial Weighted.Gauss

variable {K Γ k : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} (r : Data u k) (U : Type)

def integralMap : MvPolynomial U u.integer →+* (extVal r U).integer :=
  ((incl U).comp (MvPolynomial.map u.integer.subtype)).codRestrict _ fun p => by
    rw [Valuation.mem_integer_iff,RingHom.comp_apply,map_incl]
    exact integral p

def liftRed : MvPolynomial U u.integer →+* RF U k :=
  (incl U).comp (MvPolynomial.map r.red)

theorem integralMap_injective : Function.Injective (integralMap r U) := by
  intro p q h
  exact MvPolynomial.map_injective _ u.integer.subtype_injective
    (incl_injective U (congrArg Subtype.val h))

theorem liftRed_ne (q : MvPolynomial U u.integer) :
    liftRed r U q ≠ 0 ↔ norm u (MvPolynomial.map u.integer.subtype q) = 1 := by
  rw [liftRed,RingHom.comp_apply,map_ne_zero_iff _ (incl_injective U)]
  exact red_nonzero r _

theorem representation (x : (extVal r U).integer) :
    ∃ p q : MvPolynomial U u.integer, liftRed r U q ≠ 0 ∧
      x * integralMap r U q = integralMap r U p := by
  obtain ⟨p,q,hq,h⟩ := integral_ratio r U x
  exact ⟨p,q,(liftRed_ne r U q).mpr hq,Subtype.ext h⟩

theorem quotient_exists (x : (extVal r U).integer) :
    ∃ y : RF U k, ∀ p q : MvPolynomial U u.integer,
      x * integralMap r U q = integralMap r U p → y * liftRed r U q = liftRed r U p := by
  obtain ⟨a,b,hb,h⟩ := representation r U x
  refine ⟨liftRed r U a / liftRed r U b,fun p q hp => ?_⟩
  have he : a * q = p * b := by
    apply integralMap_injective r U
    rw [map_mul,← h,map_mul,← hp,mul_assoc,mul_assoc,mul_comm (integralMap r U b)]
  rw [div_mul_eq_mul_div,div_eq_iff hb,← map_mul,← map_mul,he]

def quotient (x : (extVal r U).integer) : RF U k :=
  Classical.choose (quotient_exists r U x)

theorem quotient_mul (x : (extVal r U).integer) (p q : MvPolynomial U u.integer)
    (h : x * integralMap r U q = integralMap r U p) :
    quotient r U x * liftRed r U q = liftRed r U p :=
  Classical.choose_spec (quotient_exists r U x) p q h

theorem quotient_map (p : MvPolynomial U u.integer) :
    quotient r U (integralMap r U p) = liftRed r U p := by
  simpa only [map_one,mul_one] using quotient_mul r U (integralMap r U p) p 1
    (by rw [map_one,mul_one])

def reduction : (extVal r U).integer →+* RF U k where
  toFun := quotient r U
  map_zero' := by simpa only [map_zero] using quotient_map r U 0
  map_one' := by simpa only [map_one] using quotient_map r U 1
  map_add' := by
    intro x y
    obtain ⟨a,b,hb,hx⟩ := representation r U x
    obtain ⟨c,d,hd,hy⟩ := representation r U y
    apply mul_right_cancel₀ (show liftRed r U (b*d) ≠ 0 by rw [map_mul]; exact mul_ne_zero hb hd)
    rw [quotient_mul r U (x+y) (a*d+c*b) (b*d) (by
      rw [map_add,map_mul,map_mul,map_mul,add_mul,← mul_assoc,hx,mul_comm (integralMap r U b),
        ← mul_assoc y,hy])]
    rw [map_add,map_mul,map_mul,map_mul,add_mul,← mul_assoc,quotient_mul r U x a b hx,
      mul_comm (liftRed r U b),← mul_assoc (quotient r U y),quotient_mul r U y c d hy]
  map_mul' := by
    intro x y
    obtain ⟨a,b,hb,hx⟩ := representation r U x
    obtain ⟨c,d,hd,hy⟩ := representation r U y
    apply mul_right_cancel₀ (show liftRed r U (b*d) ≠ 0 by rw [map_mul]; exact mul_ne_zero hb hd)
    rw [quotient_mul r U (x*y) (a*c) (b*d) (by
      rw [map_mul,map_mul,mul_mul_mul_comm,hx,hy])]
    rw [map_mul,map_mul,mul_mul_mul_comm,quotient_mul r U x a b hx,quotient_mul r U y c d hy]

@[simp] theorem reduction_map (p : MvPolynomial U u.integer) :
    reduction r U (integralMap r U p) = liftRed r U p := quotient_map r U p

end WeightedCube.Vars

end

/-!
# Center moves that keep every scalar value

Moving the center by an integral vector supported on a checked enlargement
and choosing a subset of its free coordinates is a polynomial specialization.
This gives a direct score argument that the reference chart can be frozen
through all nonimproving moves of phase two.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Module Weighted.Gauss Table

variable {Ω L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ]
    [DecidableEq Ω] (u : Valuation L Γ) (A R S : Finset Ω)
    (n : ℕ) (b : Ω → L) (p : MvPolynomial Ω L)
    (x : Ω → u.integer)

def moved (i : Ω) := b i + (x i : L)

def moveSub (i : Ω) : MvPolynomial Ω u.integer := C (x i) + limit u R i

theorem move_point (hin : R ⊆ S) (hsupp : ∀ i ∉ S, x i = 0) :
    sub (moveSub u R x) ∘ point (active S) b = point (active R) (moved u b x) := by
  funext i
  rw [Function.comp_apply,active_point,active_point,map_add,sub_C,moved,map_add,add_assoc]
  by_cases hi : i ∈ S
  · rw [if_pos hi,sub_X]
    simp only [moveSub,inc,map_add,map_C,limit]
    split <;> simp
  · have hi' : i ∉ R := fun h => hi (hin h)
    rw [if_neg hi,if_neg hi',hsupp _ hi]
    simp

theorem move_tuple (hin : R ⊆ S) (hsupp : ∀ i ∉ S, x i = 0) :
    sub (moveSub u R x) ∘ samples A S n b p = samples A R n (moved u b x) p := by
  let φ := (sub (moveSub u R x) : MvPolynomial Ω L →ₐ[L] MvPolynomial Ω L).toRingHom
  have hc : φ.comp C = C := RingHom.ext (fun c => sub_C _ c)
  have he : φ ∘ point (active S) b = point (active R) (moved u b x) :=
    move_point u R S b x hin hsupp
  change φ ∘ _ = _
  rw [map_samples,he,hc,samples]

variable [Fintype Ω] {J k : Type} [Field k] [Fintype J] [DecidableEq J]
    {B : ℕ} (r : Data u k) (v : Basis J L (restrictTotalDegree (Rows A n ⊕ A) L B))
    (hn : 1 ≤ n) (hp : Bounded n p)
    (hb : Weighted.Chart.testDegree (Fintype.card (Rows A n ⊕ A)) n ≤ B)
    {s : L} (hs : s ≠ 0)

include r hn hp hb hs in
theorem move_hold (hin : R ⊆ S) (hsupp : ∀ i ∉ S, x i = 0)
    (hscore : measure u v (noisy (samples A S n b p) s) ≤
      measure u v (noisy (samples A R n (moved u b x) p) s)) :
    ∀ t : L, u s ≤ u t → ∀ f : MvPolynomial (Rows A n ⊕ A) L,
      norm u (aeval (noisy (samples A R n (moved u b x) p) t) f) =
      norm u (aeval (noisy (samples A S n b p) t) f) := by
  let Y := samples A S n b p
  let δ := moveSub u R x
  have hnest : sub δ ∘ Y = samples A R n (moved u b x) p := move_tuple u A R S n b p x hin hsupp
  have hdeg (j : Ω) (i : Rows A n ⊕ A) : degreeOf j (sub δ (Y i)) ≤ n := by
    rw [show sub δ (Y i) = _ from congrFun hnest i]
    exact sample_degree A R n _ p hn hp j i
  have hr : 1 ≤ Fintype.card (Rows A n ⊕ A) := by
    haveI : Nonempty (Rows A n ⊕ A) := ⟨.inl (fun _ => 0)⟩
    exact Fintype.card_pos
  rw [← hnest] at hscore ⊢
  exact (r.precision_criterion Y v δ hs hr hn hb hdeg).mp
    (hscore.antisymm (noisy_measure_le Y δ v hs))

include r hn hp hb hs in
theorem phase_two_move (hin : R ⊆ S) (hsupp : ∀ i ∉ S, x i = 0)
    (hstop : measure u v (noisy (samples A S n b p) s) ≤
      measure u v (noisy (samples A R n b p) s))
    (hkeep : measure u v (noisy (samples A R n b p) s) ≤
      measure u v (noisy (samples A R n (moved u b x) p) s)) :
    ∀ t : L, u s ≤ u t → ∀ f : MvPolynomial (Rows A n ⊕ A) L,
      norm u (aeval (noisy (samples A R n (moved u b x) p) t) f) =
      norm u (aeval (noisy (samples A R n b p) t) f) := by
  have hzero : moved u b 0 = b := by funext i; simp [moved]
  have h₀ := move_hold u A R S n b p 0 r v hn hp hb hs hin (fun _ _ => rfl) (by simp only [hzero]; exact hstop)
  rw [hzero] at h₀
  intro t ht f
  exact (move_hold u A R S n b p x r v hn hp hb hs hin hsupp
    (hstop.trans hkeep) t ht f).trans (h₀ t ht f).symm

end WeightedCube.Carrier

end

/-!
# The residue field after adjoining variables

The residue of the extended valuation is the rational function field
over the old residue field. This constructs the chosen map on integral
elements, proves its unit criterion and surjectivity, and identifies the
reductions of constants and of the new variables.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Vars

open MvPolynomial Weighted.Gauss

variable {K Γ k : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} (r : Data u k) (U : Type)

theorem isUnit_iff (x : u.integer) : IsUnit x ↔ u ↑x = 1 := by
  have he : Jet.UnitAt u.integer ↑x ↔ IsUnit x := by
    constructor
    · rintro ⟨a,ha,h⟩
      exact (show a = x from Subtype.ext h.symm) ▸ ha
    · exact fun h => ⟨x,h,rfl⟩
  rw [← he,Table.Read.unit_iff (order_compares u)]
  change u ↑x = u 1 ↔ _
  rw [u.map_one]

theorem red_unit (x : u.integer) : r.red x ≠ 0 ↔ IsUnit x := by
  rw [r.unit,isUnit_iff]

theorem primitive (p : MvPolynomial U u.integer) :
    IsUnit (integralMap r U p) ↔ liftRed r U p ≠ 0 := by
  rw [isUnit_iff,liftRed_ne]
  exact iff_of_eq (congrArg (· = 1) (map_incl r U (MvPolynomial.map u.integer.subtype p)))

theorem reduction_unit (x : (extVal r U).integer) :
    reduction r U x ≠ 0 ↔ extVal r U x = 1 := by
  obtain ⟨p,q,hq,h⟩ := representation r U x
  have hu := (primitive r U q).mpr hq
  have he : reduction r U x * liftRed r U q = liftRed r U p := quotient_mul r U x p q h
  have hh : IsUnit (x * integralMap r U q) ↔ IsUnit x := by
    rw [isUnit_iff,isUnit_iff,Subring.coe_mul,map_mul,(isUnit_iff _).mp hu,mul_one]
  rw [← isUnit_iff,← hh,h,primitive,← he,mul_ne_zero_iff]
  exact (and_iff_left hq).symm

theorem reduction_onto : Function.Surjective (reduction r U) := by
  intro z
  obtain ⟨p,q,hq,rfl⟩ := ratio U z
  obtain ⟨a,rfl⟩ := MvPolynomial.map_surjective r.red r.onto p
  obtain ⟨b,rfl⟩ := MvPolynomial.map_surjective r.red r.onto q
  have hn := (map_ne_zero_iff (incl U) (incl_injective U)).mpr hq
  have hb := (primitive r U b).mpr hn
  obtain ⟨x,hx⟩ := (show integralMap r U b ∣ integralMap r U a from hb.dvd)
  refine ⟨x,((eq_div_iff hn).mpr ?_)⟩
  apply quotient_mul r U
  rw [mul_comm,hx]

def data : Data (extVal r U) (RF U k) where
  red := reduction r U
  onto := reduction_onto r U
  unit := reduction_unit r U

def integralConst : u.integer →+* (extVal r U).integer :=
  (integralMap r U).comp C

def varInt (i : U) : (extVal r U).integer := integralMap r U (X i)

theorem const_val (x : u.integer) : (integralConst r U x).val = const U x.val := by
  change incl U (MvPolynomial.map u.integer.subtype (C x)) = _
  rw [map_C]
  rfl

theorem var_val (i : U) : (varInt r U i).val = incl U (X i) := by
  change incl U (MvPolynomial.map u.integer.subtype (X i)) = _
  rw [map_X]

theorem const_red (x : u.integer) : (data r U).red (integralConst r U x) = const U (r.red x) := by
  change reduction r U (integralMap r U (C x)) = _
  rw [reduction_map,liftRed,RingHom.comp_apply,map_C]
  rfl

theorem var_red (i : U) : (data r U).red (varInt r U i) = incl U (X i) := by
  change reduction r U (integralMap r U (X i)) = _
  rw [reduction_map,liftRed,RingHom.comp_apply,map_X]

end WeightedCube.Vars

end

/-!
# Symbolic dependence on the coordinates of a center move

The center moves in D. The chart leaves R free. The two sets may overlap.
The operator `symbolic` separates the center indeterminates from the
chart and noise indeterminates. An integral specialization of the former
gives the exact translated chart polynomials. The individual degrees in
the center variables are bounded independently of the number of labels.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Module Weighted.Gauss Table

variable {Ω L Γ I : Type} [Field L] [LinearOrderedCommGroupWithZero Γ]
    [DecidableEq Ω] (u : Valuation L Γ) (A R D : Finset Ω)
    (n : ℕ) (b : Ω → L) (p : MvPolynomial Ω L) (x : D → u.integer)

def extend {K : Type} [Zero K] (x : D → K) (i : Ω) : K :=
  if hi : i ∈ D then x ⟨i,hi⟩ else 0

theorem extend_out {K : Type} [Zero K] (w : D → K) (i : Ω) (hi : i ∉ D) :
    extend D w i = 0 := dif_neg hi

theorem extend_back {K : Type} [Zero K] (w : Ω → K)
    (h : ∀ i ∉ D, w i = 0) : extend D (w ∘ Subtype.val) = w := by
  funext i
  by_cases hi : i ∈ D <;> simp [extend,hi]
  exact (h _ hi).symm

def held (R : Finset Ω) : Ω ⊕ I → Option (Ω ⊕ I)
  | .inl i => if i ∈ R then some (.inl i) else none
  | .inr j => some (.inr j)

def moving (D : Finset Ω) : Ω ⊕ I → Option D
  | .inl i => label D i
  | .inr _ => none

theorem moving_distinct : Distinct (moving (I := I) D) := by
  rintro (i|i) (j|j) k h h' <;> simp [moving] at h h'
  exact congrArg Sum.inl (label_distinct D h h')

def symbolic : MvPolynomial (Ω ⊕ I) L →+*
    MvPolynomial (Ω ⊕ I) (MvPolynomial D L) :=
  joint (held R) (moving D) 0

theorem symbolic_degree {q : MvPolynomial (Ω ⊕ I) L} (h : Bounded n q)
    (e : Ω ⊕ I →₀ ℕ) : Bounded n (coeff e (symbolic R D q)) := by
  have hres (z : MvPolynomial (Ω ⊕ I) (MvPolynomial D L)) :
      Table.restrict some z = z := by
    induction z using MvPolynomial.induction_on with
    | C x => rw [Table.restrict,eval₂Hom_C]
    | add z y hz hy => rw [map_add,hz,hy]
    | mul_X z i hz => rw [map_mul,hz,Table.restrict,eval₂Hom_X']; rfl
  have he := Table.switch (held R) some (moving D) (0 : Ω ⊕ I → L) q
  rw [hres] at he
  have hz : Bounded n (Table.swap (symbolic R D q)) := by
    rw [symbolic,he]
    exact (h.map C).local _ (moving_distinct _) _
  intro j
  apply degreeOf_le_iff.mpr
  intro d hd
  have hmem : d ∈ (Table.swap (symbolic R D q)).support := by
    apply mem_support_iff.mpr
    intro hc
    have hne := mem_support_iff.mp hd
    rw [← swap_coeff,hc,coeff_zero] at hne
    exact hne rfl
  exact (monomial_le_degreeOf _ hmem).trans (hz j)

theorem symbolic_specialize (q : MvPolynomial (Ω ⊕ I) L) :
    MvPolynomial.map (eval (u.integer.subtype ∘ x)) (symbolic R D q) =
      sub (keep I (moveSub u R (extend D x))) q := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp only [symbolic,Table.joint,RingHom.comp_apply,map_C,localize,eval₂Hom_C,eval_C,sub_C]
  | add q z hq hz => rw [map_add,map_add,hq,hz,map_add]
  | mul_X q i hq =>
    rw [map_mul,map_mul,hq,map_mul,sub_X]
    congr 1
    cases i with
    | inl i =>
      by_cases hi : i ∈ R <;> by_cases hd : i ∈ D <;>
        simp [symbolic,Table.joint,localize,point,fill,moving,held,label,hd,hi,
          inc,keep,moveSub,extend,limit]
    | inr j => simp [symbolic,Table.joint,localize,point,fill,moving,held,inc,keep]

end WeightedCube.Carrier

end

/-!
# Sparse center moves attaining an enlarged score

A specialization of the free tuple always gives an actual center move
inside the permitted set of labels. At most the number of observations
need remain free. The statement uses an infinite residue field for the
existence of the move. Numerical selection is a separate question.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Module Weighted.Gauss Table
open scoped Classical

variable {Ω L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ]
    [DecidableEq Ω] (u : Valuation L Γ) (A S : Finset Ω)
    (n : ℕ) (b : Ω → L) (p : MvPolynomial Ω L) (v : Set Ω)
    (x : v → u.integer)

def free : Finset Ω := S.filter (fun i => i ∉ v)

def translate (i : Ω) : u.integer := if i ∈ S then
  if h : i ∈ v then x ⟨i,h⟩ else 0 else 0

omit [DecidableEq Ω] in
theorem free_count {I : Type} [Fintype I] (h : Cardinal.mk (↥vᶜ) ≤ Cardinal.mk I) :
    (free S v).card ≤ Fintype.card I := by
  let f : free S v → ↥vᶜ := fun i => ⟨i.val,(Finset.mem_filter.mp i.property).2⟩
  have hf : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (Subtype.val : ↥vᶜ → Ω) e)
  have h' := (Cardinal.mk_le_of_injective hf).trans h
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_coe] at h'
  exact_mod_cast h'

theorem fixed_point :
    sub (fixed v x) ∘ point (active S) b = point (active (free S v)) (moved u b (translate u S v x)) := by
  funext i
  rw [Function.comp_apply,active_point,active_point,map_add,sub_C,moved,map_add,add_assoc]
  by_cases hi : i ∈ S
  · rw [if_pos hi,sub_X]
    by_cases h : i ∈ v <;> simp [free,inc,fixed,hi,h,translate]
  · simp [free,hi,translate]

theorem fixed_tuple :
    sub (fixed v x) ∘ samples A S n b p =
      samples A (free S v) n (moved u b (translate u S v x)) p := by
  let φ := (sub (fixed v x) : MvPolynomial Ω L →ₐ[L] MvPolynomial Ω L).toRingHom
  have hc : φ.comp C = C := RingHom.ext (fun c => sub_C _ c)
  have he : φ ∘ point (active S) b = point (active (free S v)) (moved u b (translate u S v x)) :=
    fixed_point u S b v x
  change φ ∘ _ = _
  rw [map_samples,he,hc,samples]

variable [Finite Ω] {J k : Type} [Field k] [Infinite k] [Fintype J] [DecidableEq J]
    {B : ℕ} (r : Data u k) (w : Basis J L (restrictTotalDegree (Rows A n ⊕ A) L B))

include r in
theorem sparse_move {s : L} (hs : s ≠ 0) :
    ∃ R ⊆ S, R.card ≤ Fintype.card (Rows A n ⊕ A) ∧
    ∃ c : Ω → u.integer, (∀ i ∉ S, c i = 0) ∧
      measure u w (noisy (samples A S n b p) s) =
        measure u w (noisy (samples A R n (moved u b c) p) s) ∧
      ∀ t : L, u s ≤ u t → ∀ f : MvPolynomial (Rows A n ⊕ A) L,
        norm u (aeval (noisy (samples A R n (moved u b c) p) t) f) =
        norm u (aeval (noisy (samples A S n b p) t) f) := by
  obtain ⟨v,x,hv,h⟩ := r.sparse_measure (samples A S n b p) w hs
  rw [fixed_tuple u A S n b p v x] at h
  exact ⟨free S v,Finset.filter_subset _ _,free_count S v hv,translate u S v x,
    fun i hi => by simp [translate,hi],h⟩

end WeightedCube.Carrier

end
