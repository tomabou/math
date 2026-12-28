import WeightedEdmonds.Local.Parametrization
import WeightedEdmonds.Scaling.Updates

/-!
# Sparse evaluation of any integral normalized determinantal pencil

Let G be polynomial in t and in the low labels. Over a field containing
K[t], suppose G is a scalar multiple of det(M + Σ Xᵢ Aᵢ), with rank Aᵢ
at most d. The scalar and matrices may have poles. The universal tests
are independent of the matrix size, its entries and the precision P.
For any infinite K, a nonempty open set of numerical centers permits
evaluation of all layers below P from the sparse snapshot.
-/

noncomputable section

namespace WSlope.Param

open Global MvPolynomial WScaling.Polynomial

variable {N m s d ℓ P : Nat} {K F : Type} [Field K] [Field F]

structure Represents (φ : Polynomial K →+* F) (G : MvPolynomial (Fin m) (Polynomial K))
    (M : Square N F) (A : Fin m → Square N F) (c : F) (d : Nat) : Prop where
  injective : Function.Injective φ
  rank : ∀ i, (A i).rank ≤ d
  identity : MvPolynomial.map φ G = C c * (pencil M A).det

variable {φ : Polynomial K →+* F} {G : MvPolynomial (Fin m) (Polynomial K)}
  {M : Square N F} {A : Fin m → Square N F} {c : F}

theorem Represents.degree (h : Represents φ G M A c d) (P : Nat) (b : Fin P) (i : Fin m) :
    degreeOf i (layers P G b) ≤ d := by
  apply (layer_degree φ h.injective G b.val i).trans
  rw [h.identity]
  exact (degreeOf_C_mul_le _ _ _).trans ((degree_le_rank M A i).trans (h.rank i))

theorem zero_equation (ψ : K →+* F)
    {f : Index ℓ (Local s d) → Test (Local s d) K} (hf : Vanishes (model s d K) f)
    (a : Index ℓ (Local s d)) :
    MvPolynomial.eval₂Hom ψ (0 : Local s d → F) (f a) = 0 := by
  have he : MvPolynomial.eval₂Hom ψ (0 : Coord s d → F) ∘ model s d K = 0 := by
    funext u
    rw [Function.comp_apply, model_at, reduced, Pi.zero_apply, map_zero, zero_mul, coeff_zero]
    rfl
  rw [← he]
  exact hf.specialize _ _ _

theorem Represents.block_equation [Infinite F] (h : Represents φ G M A c d)
    {f : Index ℓ (Local s d) → Test (Local s d) K} (hf : Vanishes (model s d K) f)
    (e : Block s (Fin m)) (θ : Fin m → K) (a : Index ℓ (Local s d)) :
    MvPolynomial.eval₂Hom Polynomial.C (blockCoeffs d e G (Polynomial.C ∘ θ)) (f a) = 0 := by
  apply h.injective
  rw [map_zero, MvPolynomial.map_eval₂Hom]
  have he := map_blockCoeffs (d := d) φ e G (Polynomial.C ∘ θ)
  rw [h.identity] at he
  refine (MvPolynomial.eval₂Hom_congr rfl he rfl).trans ?_
  by_cases hn : (pencil M A).det = 0
  · rw [hn, mul_zero]
    have hz : blockCoeffs d e 0 (φ ∘ Polynomial.C ∘ θ) = 0 := by
      funext i
      rw [blockCoeffs, map_zero, coeff_zero]
      rfl
    rw [hz]
    exact zero_equation _ hf a
  · exact equation_all _ e M A h.rank c hn hf a _

theorem Represents.lifts [Infinite F] (h : Represents φ G M A c d) (P : Nat)
    {f : Index ℓ (Local s d) → Test (Local s d) K} (hf : Vanishes (model s d K) f) :
    ExactLifts (coefficients d 0 (layers P G)) f := by
  intro e θ
  obtain ⟨D,hD⟩ := block_lift P d G (h.degree P) e θ
  refine ⟨D,?_⟩
  rw [hD]
  exact h.block_equation hf e θ

variable [Infinite F] [Infinite K]

theorem Represents.open_centers (h : Represents φ G M A c d) (P : Nat)
    {f : Index ℓ (Local s d) → Test (Local s d) K} (hf : Vanishes (model s d K) f)
    (hs : SparseFamily f ℓ) (hℓ : ℓ ≤ 2 ^ s) :
    HoldsOpen (fun θ => s < Fintype.card (Fin m) →
      Certified (canonical P f) (coefficients d θ (layers P G))) :=
  canonical_centers _ (h.degree P) f hs hℓ (h.lifts P hf)

end WSlope.Param

end

/-!
# The actual integral lift of each binary scaling state

The full polynomial used here serves only to prove the local hypotheses.
Its t exponents are nonnegative because the state records a true minimum.
After embedding in a field containing K[t], it equals the normalized
rescaling by the corresponding signed powers of t.
-/

noncomputable section

namespace WSlope.Param

open MvPolynomial WScaling WScaling.Polynomial WScaling.Layers

variable {m N d : Nat} {K F : Type} [Field K] [Field F]
variable {p : Poly m K} {u : Weight m} {v : State m K}

def lifted (p : Poly m K) (u : Weight m) (μ : ℤ) :
    MvPolynomial (Fin m) (_root_.Polynomial K) :=
  ∑ a ∈ p.support, monomial a (_root_.Polynomial.C (coeff a p) *
    _root_.Polynomial.X ^ (dot u a - μ).toNat)

theorem lifted_coeff (p : Poly m K) (u : Weight m) (μ : ℤ) (a : Mon m) :
    coeff a (lifted p u μ) =
      _root_.Polynomial.C (coeff a p) * _root_.Polynomial.X ^ (dot u a - μ).toNat := by
  rw [lifted,coeff_sum,Finset.sum_eq_single a]
  · rw [coeff_monomial, if_pos rfl]
  · intro b _ hb
    rw [coeff_monomial, if_neg hb]
  · intro ha
    simp [notMem_support_iff.mp ha]

theorem lift_nonnegative (hv : Valid (terms p) u v) (a : Mon m) (ha : a ∈ p.support) :
    0 ≤ dot u a - v.mu := by
  have hl := hv.1.1 _ (terms_mem.mpr ⟨a,ha,rfl⟩)
  exact sub_nonneg.mpr hl

theorem lifted_layers (hv : Valid (terms p) u v) (P : Nat) :
    layers P (lifted p u v.mu) = WScaling.Interface.current p u v.mu P := by
  funext b
  apply MvPolynomial.ext
  intro a
  rw [layers, layer_coeff, lifted_coeff, _root_.Polynomial.coeff_C_mul_X_pow,
    WScaling.Interface.current, WScaling.Interface.window, normalized_coeff]
  by_cases ha : a ∈ p.support
  · have := lift_nonnegative hv a ha
    exact if_congr (by omega) rfl rfl
  · simp [notMem_support_iff.mp ha]

def timeUnit (φ : _root_.Polynomial K →+* F) (hφ : Function.Injective φ) : Fˣ :=
  Units.mk0 (φ _root_.Polynomial.X)
    (fun h => _root_.Polynomial.X_ne_zero (hφ (h.trans (map_zero φ).symm)))

theorem timeUnit_pow (φ : _root_.Polynomial K →+* F) (hφ : Function.Injective φ)
    (k : ℤ) (hk : 0 ≤ k) :
    φ (_root_.Polynomial.X ^ k.toNat) = phase (timeUnit φ hφ) k := by
  rw [map_pow, phase, ← Int.toNat_of_nonneg hk, zpow_natCast, Units.val_pow_eq_pow_val]
  simp [timeUnit, max_eq_left hk]

theorem lifted_map (φ : _root_.Polynomial K →+* F) (hφ : Function.Injective φ)
    (hv : Valid (terms p) u v) :
    MvPolynomial.map φ (lifted p u v.mu) =
      C (phase (timeUnit φ hφ) (-v.mu)) *
        twist u (timeUnit φ hφ) (MvPolynomial.map (φ.comp _root_.Polynomial.C) p) := by
  apply MvPolynomial.ext
  intro a
  rw [MvPolynomial.coeff_map, lifted_coeff, coeff_C_mul, twist_coeff,
    MvPolynomial.coeff_map, RingHom.comp_apply]
  by_cases ha : a ∈ p.support
  · rw [map_mul, timeUnit_pow φ hφ _ (lift_nonnegative hv a ha), sub_eq_add_neg, phase_add]
    ring
  · simp [notMem_support_iff.mp ha]

end WSlope.Param

end

/-!
# Every valid weighted state has a nonempty open set of prepared centers

This connects the actual current polynomial in the scaling implementation
to the normalized determinant over the rational function field. The
coefficient rank promise is required over the original field only.
-/

noncomputable section

namespace WSlope.Param

open Global MvPolynomial WScaling WScaling.Polynomial WScaling.Layers

variable {m N d s ℓ : Nat} {K F : Type} [Field K] [Field F]
variable {u : Weight m} {v : State m K}

theorem mapped_rank (ψ : K →+* F) (A : Square N K) (h : A.rank ≤ d) :
    (A.map ψ).rank ≤ d := by
  obtain ⟨U,V,he⟩ := factor_pad A h
  rw [he, Matrix.map_mul]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

theorem mapped_pencil (ψ : K →+* F) (M : Square N K) (A : Fin m → Square N K) :
    MvPolynomial.map ψ (pencil M A).det =
      (pencil (M.map ψ) (fun i => (A i).map ψ)).det := by
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  change MvPolynomial.map ψ (WScaling.Polynomial.entry (M i j) (fun k => A k i j)) = _
  simp [WScaling.Polynomial.entry,pencil]

theorem represented_lift (φ : _root_.Polynomial K →+* F) (hφ : Function.Injective φ)
    (M : Square N K) (A : Fin m → Square N K) (ha : ∀ i, (A i).rank ≤ d)
    (hv : Valid (terms (pencil M A).det) u v) :
    ∃ (M' : Square N F) (A' : Fin m → Square N F) (c : F),
      Represents φ (lifted (pencil M A).det u v.mu) M' A' c d := by
  let ψ := φ.comp _root_.Polynomial.C
  let B := fun i => (A i).map ψ
  let z := timeUnit φ hφ
  refine ⟨M.map ψ, oscillate u z B, phase z (-v.mu), hφ, ?_, ?_⟩
  · intro i
    exact oscillate_rank u z B i (mapped_rank ψ (A i) (ha i))
  · rw [lifted_map φ hφ hv, mapped_pencil, twist_det]

theorem current_open [Infinite K] (M : Square N K) (A : Fin m → Square N K)
    (ha : ∀ i, (A i).rank ≤ d) (hv : Valid (terms (pencil M A).det) u v)
    {f : Index ℓ (Local s d) → Test (Local s d) K}
    (hf : Vanishes (model s d K) f) (hs : SparseFamily f ℓ) (hℓ : ℓ ≤ 2 ^ s) (P : Nat) :
    HoldsOpen (fun θ => s < Fintype.card (Fin m) →
      Certified (canonical P f)
        (coefficients d θ (WScaling.Interface.current (pencil M A).det u v.mu P))) := by
  let F := FractionRing (_root_.Polynomial K)
  let φ := algebraMap (_root_.Polynomial K) F
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  letI : Infinite F := Infinite.of_injective (φ ∘ _root_.Polynomial.C)
    (hφ.comp _root_.Polynomial.C_injective)
  obtain ⟨_,_,_,h⟩ := represented_lift φ hφ M A ha hv
  rw [← lifted_layers hv P]
  exact h.open_centers P hf hs hℓ

end WSlope.Param

end

/-!
# A common point satisfying every visited local obligation

The proof follows the finite signed binary command trace. At each step
intersect the open sets for old-state reconstruction, detecting the loss
with a singleton probe, and all remaining commands. No state from the
reference support interpreter is supplied to the sparse program.
-/

noncomputable section

namespace WSlope.Param

open Global MvPolynomial WScaling WScaling.Polynomial WScaling.Interface

variable {m N d s ℓ : Nat} {K : Type} [Field K]
variable {u w : Weight m} {v t : State m K}

theorem augmented_rank (A : Fin m → Square N K) (ha : ∀ i, (A i).rank ≤ d)
    (i : Fin (m+N*N)) : (augment A i).rank ≤ max 1 d := by
  cases i using Fin.addCases with
  | left i =>
      simp only [augment,appendFun,Fin.addCases_left]
      exact (ha i).trans (le_max_right _ _)
  | right j =>
      obtain ⟨U,V,he⟩ := unit_factored (K := K) j
      simp only [augment,appendFun,Fin.addCases_right,he]
      exact (Matrix.rank_mul_le_left U V).trans
        ((Matrix.rank_le_width U).trans (le_max_left _ _))

theorem pencil_degree (M : Square N K) (A : Fin m → Square N K)
    (ha : ∀ i, (A i).rank ≤ d) (i : Fin m) :
    degreeOf i (pencil M A).det ≤ d := (degree_le_rank _ _ _).trans (ha i)

end WSlope.Param

end

/-!
# All ground fields

The rational function field in one indeterminate is an infinite scalar
extension of every field. It supplies interpolation nodes and numerical
centers for the semantic correctness theorem. This mathematical extension
is used only to prove existence. The finite-grid implementation and its
cost analysis are discussed separately in the article.
-/

noncomputable section

namespace WSlope.Param

open Global WScaling WScaling.Polynomial WScaling.Interface

abbrev Extension (K : Type) [Field K] := FractionRing (_root_.Polynomial K)

def embed (K : Type) [Field K] : K →+* Extension K :=
  (algebraMap (_root_.Polynomial K) (Extension K)).comp _root_.Polynomial.C

theorem extension_infinite (K : Type) [Field K] : Infinite (Extension K) :=
  Infinite.of_injective (algebraMap (_root_.Polynomial K) (Extension K))
    (IsFractionRing.injective _ _)

end WSlope.Param

end

/-!
# Degree in the center coordinates

The input coefficients at symbolic displacement have total degree at
most dm in the m center variables. Formal differentiation in the
independent noise variables does not increase that degree.
-/

noncomputable section

namespace WSlope.Param

open Global MvPolynomial

variable {P d s a b : Nat} {μ σ τ K ι : Type} [Field K]

theorem Bounded.mono {p : Nested τ σ K} (h : Bounded p a) (hl : a ≤ b) : Bounded p b :=
  fun m => (h m).trans hl

theorem bound_sum (S : Finset ι) (p : ι → Nested τ σ K)
    (h : ∀ i ∈ S, Bounded (p i) a) : Bounded (∑ i ∈ S, p i) a := by
  intro m
  rw [coeff_sum]
  exact totalDegree_finsetSum_le fun i hi => h i hi m

theorem bound_prod (S : Finset ι) (p : ι → Nested τ σ K)
    (u : ι → Nat) (h : ∀ i, Bounded (p i) (u i)) :
    Bounded (∏ i ∈ S, p i) (∑ i ∈ S, u i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty,Finset.sum_empty]
      simpa using (boundInt (τ := τ) (σ := σ) (K := K) 1)
  | @insert i S hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi]
      exact (h i).mul ih

theorem Bounded.pow {p : Nested τ σ K} (h : Bounded p a) (n : Nat) :
    Bounded (p ^ n) (n*a) := by
  induction n with
  | zero =>
      rw [pow_zero,zero_mul]
      simpa using (boundInt (τ := τ) (σ := σ) (K := K) 1)
  | succ n ih =>
      rw [pow_succ,Nat.succ_mul]
      exact ih.mul h

theorem Bounded.diff {p : Nested τ σ K} (h : Bounded p a) (i : σ) :
    Bounded (pderiv i p) a := by
  classical
  rw [p.as_sum, map_sum]
  apply bound_sum
  intro m _
  rw [pderiv_monomial]
  intro v
  rw [coeff_monomial]
  split
  · apply (totalDegree_mul _ _).trans
    have hc : ((m i : Nat) : MvPolynomial τ K).totalDegree = 0 := by
      rw [← map_natCast (C : K →+* MvPolynomial τ K), totalDegree_C]
    rw [hc, add_zero]
    exact h m
  · simp

variable [Fintype μ] [DecidableEq μ]

omit [DecidableEq μ] in
theorem shifted_monomial_degree (v : Exponents μ d) :
    Bounded (WeightedCube.shift X
      (monomial (box μ d v) 1 : Nested μ μ K)) (Fintype.card μ * d) := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp), map_prod]
  have hu : (∑ _ : μ, d) = Fintype.card μ * d := by simp
  rw [← hu]
  apply bound_prod _ _ (fun _ => d)
  intro i
  rw [map_pow, WeightedCube.shift, MvPolynomial.eval₂Hom_X']
  have h : Bounded (X i + C (X i) : Nested μ μ K) 1 :=
    ((boundX i).mono (Nat.zero_le 1)).add (boundC (totalDegree_X i).le)
  apply (h.pow _).mono
  rw [box_apply, mul_one]
  exact Nat.le_of_lt_succ (v i).isLt

theorem generic_degree (A : Full P d μ K) (b : Fin P) (v : Exponents μ d) :
    (genericTable A b v).totalDegree ≤ Fintype.card μ * d := by
  unfold genericTable moved translateVec transformVec
  apply totalDegree_finsetSum_le
  intro w _
  apply (totalDegree_mul _ _).trans
  rw [mapFull,totalDegree_C,add_zero]
  exact shifted_monomial_degree w _

end WSlope.Param

end

/-!
# Degree of noisy tests and all their leading rows

The degree cost of evaluating a test at the symbolic center is its total
degree times the center degree. Neither extraction of the precision level
nor coefficient comparison in the noise adds to this cost.
-/

noncomputable section

namespace WSlope.Param

open Global MvPolynomial

variable {P s d a b : Nat} {τ μ σ K ι : Type} [Field K]

def CurveBound (p : Curve σ (MvPolynomial τ K)) (a : Nat) : Prop :=
  ∀ k, Bounded (p.coeff k) a

theorem CurveBound.mono {p : Curve σ (MvPolynomial τ K)} (h : CurveBound p a) (hl : a ≤ b) :
    CurveBound p b := fun k => (h k).mono hl

theorem CurveBound.add {p q : Curve σ (MvPolynomial τ K)} (hp : CurveBound p a)
    (hq : CurveBound q a) : CurveBound (p+q) a := by
  intro k
  rw [Polynomial.coeff_add]
  exact (hp k).add (hq k)

theorem CurveBound.mul {p q : Curve σ (MvPolynomial τ K)} (hp : CurveBound p a)
    (hq : CurveBound q b) : CurveBound (p*q) (a+b) := by
  intro k
  rw [Polynomial.coeff_mul]
  exact bound_sum _ _ fun z _ => (hp z.1).mul (hq z.2)

theorem curveC {p : Nested τ σ K} (h : Bounded p a) :
    CurveBound (Polynomial.C p) a := by
  intro k
  rw [Polynomial.coeff_C]
  split
  · exact h
  · intro m
    simp

theorem curveX : CurveBound (Polynomial.X : Curve σ (MvPolynomial τ K)) 0 := by
  intro k
  rw [Polynomial.coeff_X]
  split
  · simpa using (boundInt (τ := τ) (σ := σ) (K := K) 1)
  · intro m
    simp

theorem CurveBound.pow {p : Curve σ (MvPolynomial τ K)} (h : CurveBound p a) (n : Nat) :
    CurveBound (p^n) (n*a) := by
  induction n with
  | zero =>
      rw [pow_zero,zero_mul]
      have h1 : Bounded (1 : Nested τ σ K) 0 := by simpa using
        (boundInt (τ := τ) (σ := σ) (K := K) 1)
      simpa using curveC h1
  | succ n ih =>
      rw [pow_succ,Nat.succ_mul]
      exact ih.mul h

theorem curveSum (S : Finset ι) (p : ι → Curve σ (MvPolynomial τ K))
    (h : ∀ i ∈ S, CurveBound (p i) a) : CurveBound (∑ i ∈ S, p i) a := by
  intro k
  rw [Polynomial.finset_sum_coeff]
  exact bound_sum _ _ fun i hi => h i hi k

theorem curveProd (S : Finset ι) (p : ι → Curve σ (MvPolynomial τ K)) (u : ι → Nat)
    (h : ∀ i, CurveBound (p i) (u i)) : CurveBound (∏ i ∈ S, p i) (∑ i ∈ S, u i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty,Finset.sum_empty]
      simpa using (curveX (τ := τ) (σ := σ) (K := K)).pow 0
  | @insert i S hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi]
      exact (h i).mul ih

theorem center_degree (slice : Slice P σ (MvPolynomial τ K))
    (hd : ∀ k x, (slice k x).totalDegree ≤ a) (x : σ) :
    CurveBound (centerInput slice x) a := by
  unfold centerInput
  apply CurveBound.add
  · apply curveSum
    intro k _
    apply ((curveC (boundC (hd k x))).mul (curveX.pow k.val)).mono
    simp
  · apply ((curveX.pow P).mul (curveC (boundX x))).mono
    simp

theorem test_degree [Fintype σ] (slice : Slice P σ (MvPolynomial τ K))
    (hd : ∀ k x, (slice k x).totalDegree ≤ a) (f : Test σ K)
    (hb : ∀ m ∈ f.support, mass m ≤ b) :
    CurveBound (atCenter slice (MvPolynomial.map C f)) (b*a) := by
  unfold atCenter
  rw [f.as_sum, map_sum, map_sum]
  apply curveSum
  intro m hm
  rw [MvPolynomial.map_monomial, MvPolynomial.eval₂Hom_monomial,
    Finsupp.prod_fintype _ _ (by simp), RingHom.comp_apply]
  have hc := curveC (σ := σ) (boundC (le_of_eq (totalDegree_C (σ := τ) (coeff m f))))
  have hp := curveProd Finset.univ (fun x => (centerInput slice x) ^ m x)
    (fun x => m x * a) (fun x => (center_degree slice hd x).pow _)
  apply (hc.mul hp).mono
  rw [zero_add, ← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ (hb m hm)

theorem lead_degree [Fintype μ] [DecidableEq μ] [Fintype ι] (A : Full P d μ K)
    (e : Block s μ) (tests : ι → Test (Local s d) K) (ord : ι → Nat) (i : ι) :
    Bounded (lead A e tests ord i) (testDegree tests * (Fintype.card μ * d)) :=
  test_degree (centerPart e (observe s (genericTable A))) (fun k x =>
    generic_degree A k (insertLocal e x)) (tests i) (testDegree_bound tests i) (ord i)

end WSlope.Param

end

/-!
# Quantitative nonempty open conditions

A degree budget for the witness polynomial is additive under conjunction.
For a response minor it is at most the number of unknown coordinates
times the degree of an individual row coefficient.
-/

noncomputable section

namespace WSlope.Param

open Global MvPolynomial

variable {μ σ ι K : Type} [Field K] {a b : Nat}

def Budget (p : (μ → K) → Prop) (a : Nat) : Prop :=
  ∃ f : MvPolynomial μ K, f ≠ 0 ∧ f.totalDegree ≤ a ∧ ∀ θ, MvPolynomial.eval θ f ≠ 0 → p θ

theorem Budget.mono {p q : (μ → K) → Prop} (h : Budget p a)
    (hp : ∀ θ, p θ → q θ) : Budget q a := by
  obtain ⟨f,hf,hd,he⟩ := h
  exact ⟨f,hf,hd,fun θ hθ => hp θ (he θ hθ)⟩

theorem Budget.weaken {p : (μ → K) → Prop} (h : Budget p a)
    (hab : a ≤ b) : Budget p b := by
  obtain ⟨f,hf,hd,he⟩ := h
  exact ⟨f,hf,hd.trans hab,he⟩

theorem Budget.and {p q : (μ → K) → Prop} (h : Budget p a)
    (h' : Budget q b) : Budget (fun θ => p θ ∧ q θ) (a+b) := by
  obtain ⟨f,hf,hd,he⟩ := h
  obtain ⟨g,hg,hd',he'⟩ := h'
  refine ⟨f*g,mul_ne_zero hf hg,(totalDegree_mul _ _).trans (Nat.add_le_add hd hd'),?_⟩
  intro θ hθ
  rw [map_mul] at hθ
  exact ⟨he θ (left_ne_zero_of_mul hθ),he' θ (right_ne_zero_of_mul hθ)⟩

theorem budget_all [Fintype ι] {p : ι → (μ → K) → Prop}
    (h : ∀ i, Budget (p i) a) :
    Budget (fun θ => ∀ i, p i θ) (Fintype.card ι * a) := by
  classical
  unfold Budget at h
  choose f hf hd hp using h
  refine ⟨∏ i, f i, Finset.prod_ne_zero_iff.mpr (fun i _ => hf i), ?_, ?_⟩
  · apply (totalDegree_finset_prod _ _).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun i => (f i).totalDegree)
      (g := fun _ => a) (fun i _ => hd i)
  · intro θ hr i
    rw [map_prod] at hr
    exact hp i θ (Finset.prod_ne_zero_iff.mp hr i (Finset.mem_univ i))

theorem det_degree [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (MvPolynomial μ K))
    (h : ∀ i j, (M i j).totalDegree ≤ a) :
    M.det.totalDegree ≤ Fintype.card ι * a := by
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro p _
  apply (totalDegree_mul _ _).trans
  have hz (z : ℤ) : (z : MvPolynomial μ K).totalDegree = 0 := by
    rw [← map_intCast (C : K →+* MvPolynomial μ K), totalDegree_C]
  rw [hz,zero_add]
  apply (totalDegree_finset_prod _ _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun i => (M (p i) i).totalDegree)
    (g := fun _ => a) (fun i _ => h _ _)

end WSlope.Param

end

/-!
# A polynomial degree bound for the certificate of an entire chart

Starting at any certified point, keep a maximal response minor and one
attaining coefficient for each group. Their product yields a degree bound
uniform in the current precision. The universal identities are preserved
under all changes of center.
-/

noncomputable section

namespace WSlope.Param

open Global MvPolynomial

variable {P s d : Nat} {μ ι K : Type} [Field K] [Fintype ι] [Fintype μ] [DecidableEq μ]

def blockCost (m : Nat) (tests : ι → Test (Local s d) K) :=
  let D := testDegree tests * (m*d)
  Fintype.card (Missing (Known s d)) * D + Fintype.card ι * D

def chartCost (m : Nat) (tests : ι → Test (Local s d) K) :=
  m^s * blockCost m tests

omit [DecidableEq μ] in
theorem card_blocks : Fintype.card (Block s μ) ≤ (Fintype.card μ)^s := by
  have he : Function.Injective (fun e : Block s μ => (e : Fin s → μ)) :=
    fun _ _ h => Function.Embedding.ext (congrFun h)
  have hh := Fintype.card_le_of_injective _ he
  rw [Fintype.card_fun,Fintype.card_fin] at hh
  exact hh

end WSlope.Param

end

/-!
# A uniform finite grid for all numerical choices in one execution

The same random vector is reused in every scaling round and every
local interpolation. A simultaneous Schwartz–Zippel bound suffices
for the entire adaptive computation.
-/

noncomputable section

namespace WSlope.Param

open Global WScaling WScaling.Polynomial WScaling.Interface
open scoped NNRat Classical

variable {m N a : Nat} {K : Type} [Field K]

theorem Budget.grid_hit {p : (Fin m → K) → Prop} (h : Budget p a)
    (grid : Finset K) (hg : a < grid.card) :
    ∃ θ, (∀ i, θ i ∈ grid) ∧ p θ := by
  obtain ⟨f,hf,hd,hp⟩ := h
  obtain ⟨θ,hθ,hh⟩ := hit f hf grid (lt_of_le_of_lt hd hg)
  exact ⟨θ,hθ,hp θ hh⟩

end WSlope.Param

end

/-!
# Extending the center solely for the proof

A chart over K acquires a useful point over a larger field. Polynomial
lower bounds descend coefficientwise. Attainment and a response minor at
the extension point provide nonzero polynomials over K itself.
-/

noncomputable section

namespace WSlope.Param

open Global MvPolynomial

variable {P s d : Nat} {μ ι K F : Type} [Field K] [Field F]
variable [Fintype μ] [DecidableEq μ]

def extendSystem (φ : K →+* F) (sys : System s d ι K) : System s d ι F :=
  ⟨mapTests φ sys.tests,sys.peers,sys.bound⟩

theorem lead_map (φ : K →+* F) (A : Full P d μ K) (e : Block s μ)
    (t : ι → Test (Local s d) K) (ord : ι → Nat) :
    mapTests (MvPolynomial.map φ) (lead A e t ord) =
    lead (mapFull φ A) e (mapTests φ t) ord := by
  have he : (MvPolynomial.map φ).comp (C (σ := μ)) = C.comp φ :=
    RingHom.ext fun a => MvPolynomial.map_C _ _
  have hx : MvPolynomial.map φ ∘ X = (X : μ → MvPolynomial μ F) :=
    by funext i; simp
  rw [lead,lead,map_knownReduced,map_centerPart,map_observe,
    genericTable,genericTable,map_moved,map_full_comp,map_full_comp,
    map_tests_comp,map_tests_comp,he,hx]

theorem lower_descent (φ : K →+* F) (A : Full P d μ K) (e : Block s μ)
    (t : ι → Test (Local s d) K) (ord : ι → Nat)
    (h : UniversalLower (mapFull φ A) e (mapTests φ t) ord) :
    UniversalLower A e t ord := by
  intro a k hk
  let u := fun _ : ι => k
  change lead A e t u a = 0
  apply MvPolynomial.map_injective (MvPolynomial.map φ)
    (MvPolynomial.map_injective φ φ.injective)
  rw [map_zero]
  change mapTests (MvPolynomial.map φ) (lead A e t u) a = 0
  rw [lead_map]
  exact h a k hk

theorem witness_descent (φ : K →+* F) (A : Full P d μ K) (e : Block s μ)
    (sys : System s d ι K) (ord : ι → Nat) (r : μ → F)
    (h : CertifiedAt (extendSystem φ sys) (moved (mapFull φ A) r) e ord) :
    Global.Witness sys A e ord φ r := by
  have hl := h.lower.moved (-r)
  rw [moved_compose,neg_add_cancel,moved_zero] at hl
  exact ⟨lower_descent φ _ _ _ _ hl,h.common,h.attained,h.good⟩

end WSlope.Param

end

/-!
# Base-field degree bounds from a chart over a larger field

The extension is used to locate nonzero coefficients of polynomials
with coefficients in the base field. The final witness polynomial and
the sampled center both lie over the base field.
-/

noncomputable section

namespace WSlope.Param

open Global MvPolynomial

variable {μ σ ι K F : Type} [Field K] [Field F] {a : Nat}

theorem ext_nonzero (p : Nested μ σ K) (h : Bounded p a)
    (φ : MvPolynomial μ K →+* F) (hr : MvPolynomial.map φ p ≠ 0) :
    Budget (fun θ => MvPolynomial.map (MvPolynomial.eval θ) p ≠ 0) a := by
  obtain ⟨m,hm⟩ := MvPolynomial.support_nonempty.mpr hr
  have hn := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_map] at hn
  refine ⟨coeff m p,fun hz => hn (by rw [hz,map_zero]),h m,?_⟩
  intro θ hθ hz
  apply hθ
  rw [← MvPolynomial.coeff_map,hz,coeff_zero]

theorem ext_good [Fintype σ] [DecidableEq σ] (known : σ → Prop) [DecidablePred known]
    (g : ι → Nested μ σ K) (h : ∀ i, Bounded (g i) a) (φ : MvPolynomial μ K →+* F)
    (hg : Good known (mapTests φ g)) :
    Budget (fun θ => Good known (mapTests (MvPolynomial.eval θ) g))
      (Fintype.card (Missing known) * a) := by
  obtain ⟨row,expo,hu⟩ := exists_minor known (mapTests φ g) hg
  have hn := hu.ne_zero
  rw [← map_systemMatrix, ← RingHom.map_det] at hn
  refine ⟨(systemMatrix known row expo g).det, fun hz => hn (by rw [hz,map_zero]), ?_,?_⟩
  · apply det_degree
    intro i j
    change (coeff (expo i) (tangent (g (row i)) (unitVec _ j.val))).totalDegree ≤ a
    rw [tangent_unit]
    exact (h _).diff _ _
  · intro θ hθ
    rw [RingHom.map_det, map_systemMatrix] at hθ
    exact matrix_good known row expo _ (isUnit_iff_ne_zero.mpr hθ)

variable {P s d : Nat} [Fintype ι] [Fintype μ] [DecidableEq μ]

theorem ext_block (A : Full P d μ K) (sys : System s d ι K)
    (e : Block s μ) (ord : ι → Nat) (φ : K →+* F) (r : μ → F)
    (hr : Global.Witness sys A e ord φ r) :
    Budget (fun θ => CertifiedAt sys (moved A θ) e ord)
      (blockCost (Fintype.card μ) sys.tests) := by
  let g := lead A e sys.tests ord
  let D := testDegree sys.tests * (Fintype.card μ * d)
  have hd : ∀ i, Bounded (g i) D := lead_degree A e sys.tests ord
  have hg := hr.good
  rw [← lead_at] at hg
  have ho := ext_good (Known s d) g hd (MvPolynomial.eval₂Hom φ r) hg
  have ha : ∀ a, Budget (fun θ => ∃ b ∈ sys.peers a,
      mapTests (MvPolynomial.eval θ) g b ≠ 0) D := by
    intro a
    obtain ⟨b,hb,hn⟩ := hr.attained a
    rw [← lead_at] at hn
    exact (ext_nonzero (g b) (hd b) (MvPolynomial.eval₂Hom φ r) hn).mono (fun _ hz => ⟨b,hb,hz⟩)
  apply (ho.and (budget_all ha)).mono
  intro θ hθ
  refine ⟨hr.lower.moved θ,hr.common,?_,?_⟩
  · rw [← lead_eval]
    exact hθ.2
  · rw [← lead_eval]
    exact hθ.1

theorem ext_chart (A : Full P d μ K) (sys : System s d ι K)
    (φ : K →+* F) (r : μ → F)
    (hb : ∃ B : Nat, B * P ≤ sys.bound ∧ ∀ a, ∀ m ∈ (sys.tests a).support, mass m ≤ B)
    (hr : Certified (extendSystem φ sys) (moved (mapFull φ A) r)) :
    Budget (fun θ => Certified sys (moved A θ)) (chartCost (Fintype.card μ) sys.tests) := by
  have hh : ∀ e, Budget (fun θ => ∃ ord, CertifiedAt sys (moved A θ) e ord)
      (blockCost (Fintype.card μ) sys.tests) := by
    intro e
    obtain ⟨ord,he⟩ := hr.2 e
    exact (ext_block A sys e ord φ r (witness_descent φ A e sys ord r he)).mono (fun _ h => ⟨ord,h⟩)
  exact ((budget_all hh).mono (fun _ h => ⟨hb,h⟩)).weaken
    (Nat.mul_le_mul_right _ card_blocks)

end WSlope.Param

end

/-!
# Local certification over any field

It suffices to prove the lift identities over one infinite extension.
All numerical operations and all equations used by the solver remain
over the original field, including over a finite field.
-/

noncomputable section

namespace WSlope.Param

open Global Raw MvPolynomial

variable {P s d ℓ : Nat} {μ σ ι K F : Type} [Field K] [Field F]

theorem mem_before_map (φ : K →+* F) {p : Test σ K} {m : σ →₀ Nat}
    (h : m ∈ (MvPolynomial.map φ p).support) : m ∈ p.support := by
  rw [mem_support_iff,MvPolynomial.coeff_map,map_ne_zero] at h
  exact mem_support_iff.mpr h

theorem degree_before_map (φ : K →+* F) (p : Test σ K) (j : σ) :
    degreeOf j (MvPolynomial.map φ p) ≤ degreeOf j p :=
  degreeOf_le_iff.mpr (fun _ h => monomial_le_degreeOf j (mem_before_map φ h))

theorem sparse_extension (φ : K →+* F) (f : ι → Test σ K) (h : SparseFamily f ℓ) :
    SparseFamily (mapTests φ f) ℓ := by
  refine ⟨fun a hz => h.nonzero a (MvPolynomial.map_injective φ φ.injective
    (hz.trans (map_zero _).symm)),?_⟩
  intro t
  obtain ⟨a,ha,hh⟩ := h.sparse t
  exact ⟨a,fun i => (degree_before_map φ _ i).trans (ha i),
    fun i hi => Nat.eq_zero_of_le_zero ((degree_before_map φ _ i).trans (hh i hi).le)⟩

variable [Fintype ι] [Fintype μ] [DecidableEq μ]

theorem chart_over_base [Infinite F] (φ : K →+* F) (A : Full P d μ K)
    (f : ι → Test (Local s d) K) (hf : SparseFamily f ℓ) (hℓ : ℓ ≤ 2 ^ s)
    (hl : ExactLifts (mapFull φ A) (mapTests φ f)) :
    Budget (fun θ => s < Fintype.card μ → Certified (canonical P f) (moved A θ))
      (chartCost (Fintype.card μ) (boxTests f)) := by
  by_cases hs : s < Fintype.card μ
  · let sys := extendSystem φ (canonical P f)
    let vp := coverPos (box (Fin s) d) f
    have hh : Expanded (box (Fin s) d) vp (mapTests φ f) sys.tests :=
      cast_expanded φ _ _ f _ (cover_expands _ f)
    have hb : ∃ B, B * P ≤ sys.bound ∧ ∀ a, ∀ m ∈ (sys.tests a).support, mass m ≤ B := by
      refine ⟨testDegree (boxTests f),le_rfl,?_⟩
      exact fun i _ hi => testDegree_bound (boxTests f) i _ (mem_before_map φ hi)
    have ho := certified_open hs _ _ (sparse_extension φ f hf) hℓ hl vp
      (cover_zero _ f) sys hh rfl hb
    obtain ⟨r,hr⟩ := ho.exists_point
    exact (ext_chart A (canonical P f) φ r
      ⟨testDegree (boxTests f),le_rfl,testDegree_bound _⟩ hr).mono (fun _ h _ => h)
  · exact ⟨1,one_ne_zero,by simp,fun _ _ ht => False.elim (hs ht)⟩

end WSlope.Param

end
