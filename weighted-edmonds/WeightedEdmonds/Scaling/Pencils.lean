import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import WeightedEdmonds.Scaling.Charts
import WeightedEdmonds.Scaling.Polynomials
import WeightedEdmonds.Valuation.Scales

/-
Coefficientwise reduction and the gradient of the reduced polynomial.
The two possible orders of these operations give the same matrix.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial

variable {K R k Γ I T D : Type*} [CommRing K] [CommRing R] [Field k]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation R Γ}
    {φ : K →+* R} {y : I → R} {t : K}

theorem integral_lift (p : MvPolynomial I R) (hp : (Gauge.ofVal v).gauss p ≤ 1) :
    ∃ q : MvPolynomial I v.integer, MvPolynomial.map v.integer.subtype q = p := by
  change p ∈ Set.range (MvPolynomial.map v.integer.subtype)
  rw [mem_range_map_iff_coeffs_subset]
  intro a ha
  obtain ⟨m,_,rfl⟩ := mem_coeffs_iff.mp ha
  exact ⟨⟨_,(Gauge.ofVal v).gauss_le.mp hp m⟩,rfl⟩

def reduced (π : v.integer →+* k) (p : MvPolynomial I R)
    (hp : (Gauge.ofVal v).gauss p ≤ 1) : MvPolynomial I k :=
  MvPolynomial.map π (integral_lift p hp).choose

theorem reduced_derivative (π : v.integer →+* k) (p : MvPolynomial I R)
    (hp : (Gauge.ofVal v).gauss p ≤ 1) (i : I) (m : I →₀ ℕ) :
    coeff m (pderiv i (reduced π p hp)) =
      π ⟨coeff m (pderiv i p),
        ((Gauge.ofVal v).coeff_le _ _).trans (((Gauge.ofVal v).derivative_le _ _).trans hp)⟩ := by
  rw [reduced,pderiv_map,coeff_map]
  apply congrArg π
  apply Subtype.ext
  have he := congrArg (fun f : MvPolynomial I R => coeff m (pderiv i f))
    (integral_lift p hp).choose_spec
  simpa only [pderiv_map,coeff_map] using he

/-- Index T can also contain the exponents of extra displacement
variables. In that case every row here is a coefficient in both blocks. -/
def reducedGradient (π : v.integer →+* k) (f : T → MvPolynomial I K) (col : D → I)
    (hf : ∀ a, disc (Gauge.ofVal v) φ y t (f a) ≤ 1) :
    Matrix (T × (I →₀ ℕ)) D k :=
  Matrix.of fun a j =>
    coeff a.2 (pderiv (col j) (reduced π (noise φ y t (f a.1)) (hf a.1)))

theorem reducedGradient_eq (π : v.integer →+* k) (f : T → MvPolynomial I K) (col : D → I)
    (hf : ∀ a, disc (Gauge.ofVal v) φ y t (f a) ≤ 1) :
    reducedGradient π f col hf = residueMatrix π _ (gradient_integral f col hf) := by
  ext a j
  exact reduced_derivative π _ (hf a.1) (col j) a.2

theorem witness_iff_independent [Fintype D] [DecidableEq D] (π : v.integer →+* k)
    (hπ : ∀ x, π x ≠ 0 ↔ v x = 1)
    (f : T → MvPolynomial I K) (col : D → I)
    (hf : ∀ a, disc (Gauge.ofVal v) φ y t (f a) ≤ 1) :
    MinorAt (Gauge.ofVal v) (gradient φ y t f col) 1 ↔
      LinearIndependent k (reducedGradient π f col hf).col := by
  rw [reducedGradient_eq,residue_independent π hπ]

end WScaling.Change

end

/-
The valuation and rank conditions together. The test input is a family
of polynomials in displacement variables V, with coefficients polynomial
in the observed tuple. For the application this is the expansion of
t^(-e_f(q)) f(τ(v) Z), before substituting Z = H + t^q U.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial

variable {K R S k Γ I T D V : Type*} [CommRing K] [CommRing R] [CommRing S] [Field k]
    [LinearOrderedCommGroupWithZero Γ]
    {v : Gauge R Γ} {φ : K →+* R} {y : I → R} {t : K}
    {w : Gauge S Γ} {ψ : K →+* S} {z : I → S}

theorem Gauge.attained (v : Gauge R Γ) (p : MvPolynomial I R) :
    ∃ m, v.gauss p = v (coeff m p) := by
  by_cases hn : p = 0
  · refine ⟨0,?_⟩
    rw [hn,coeff_zero,v.zero,← Gauge.poly_apply,(v.poly I).zero]
  obtain ⟨m,_,hm⟩ := Finset.exists_mem_eq_sup p.support (support_nonempty.mpr hn)
    (fun m => v (coeff m p))
  exact ⟨m,hm⟩

end WScaling.Change

end

section
/-
The signed scaling identities as identities of coefficients of actual
Laurent polynomials. The table, minimum and precision invariants follow at
the same time. This identifies the support updates with Laurent operations.
-/

namespace WScaling.Polynomial
open MvPolynomial
variable {n : ℕ} {K : Type} [CommRing K]
variable {P : Poly n K} {u : Weight n} {s : State n K} {d e : ℤ}

/-- G = t^(-mu) F(t^u X). -/
noncomputable def normalized (u : Weight n) (mu : ℤ) (P : Poly n K) : Laurent n K :=
  AddMonoidAlgebra.single (-mu) 1 * weight u P

theorem normalized_apply (u : Weight n) (mu : ℤ) (P : Poly n K) (j : ℤ) :
    normalized u mu P j = weight u P (mu + j) := by
  rw [normalized, AddMonoidAlgebra.single_mul_apply, one_mul, neg_neg]

theorem normalized_coeff (u : Weight n) (mu : ℤ) (P : Poly n K) (j : ℤ) (a : Mon n) :
    coeff a (normalized u mu P j) = if dot u a - mu = j then coeff a P else 0 := by
  rw [normalized_apply, weight_coeff]
  exact if_congr (by omega) rfl rfl

theorem normalized_mem (u : Weight n) (mu : ℤ) (P : Poly n K) (j : ℤ) (a : Mon n) :
    a ∈ (normalized u mu P j).support ↔ a ∈ P.support ∧ dot u a - mu = j := by
  rw [mem_support_iff, normalized_coeff, mem_support_iff]
  by_cases h : dot u a - mu = j <;> simp [h]

/-- Every slice retains the same individual and total degree bounds. -/
theorem normalized_degrees (u : Weight n) (mu : ℤ) (P : Poly n K) (j : ℤ) :
    (normalized u mu P j).totalDegree ≤ P.totalDegree ∧
    ∀ i, degreeOf i (normalized u mu P j) ≤ degreeOf i P := by
  have hsub : (normalized u mu P j).support ⊆ P.support :=
    fun a ha => ((normalized_mem _ _ _ _ _).mp ha).1
  exact ⟨totalDegree_le_of_support_subset hsub,
    fun i => degreeOf_le_iff.mpr (fun _ ha => monomial_le_degreeOf i (hsub ha))⟩

def HasOrder (L : Laurent n K) (a : ℤ) : Prop :=
  (∀ j, j < a → L j = 0) ∧ L a ≠ 0

theorem normalized_order {mu a : ℤ} (hm : IsMin (terms P) u (mu + a)) :
    HasOrder (normalized u mu P) a := by
  constructor
  · intro j hj
    apply MvPolynomial.eq_zero_iff.mpr
    intro b
    rw [normalized_coeff]
    split
    next he =>
      by_contra hn
      have hh := hm.1 _ (terms_mem.mpr ⟨b, mem_support_iff.mpr hn, rfl⟩)
      change mu + a ≤ dot u b at hh
      omega
    next => rfl
  · obtain ⟨x, hx, hv⟩ := hm.2
    obtain ⟨b, hb, rfl⟩ := terms_mem.mp hx
    change dot u b = mu + a at hv
    have h := mem_support_iff.mp ((normalized_mem u mu P a b).mpr ⟨hb, by omega⟩)
    intro he
    exact h (by rw [he, coeff_zero])

theorem valid_order (hs : Valid (terms P) u s) :
    HasOrder (normalized u s.mu P) 0 :=
  normalized_order (by rw [Int.add_zero]; exact hs.1)

/-- The even terms of the doubled state are unchanged and all odd terms vanish. -/
theorem normalized_double (u : Weight n) (mu : ℤ) (P : Poly n K) (j : ℤ) :
    normalized (fun i => 2 * u i) (2 * mu) P (2*j) = normalized u mu P j ∧
    normalized (fun i => 2 * u i) (2 * mu) P (2*j+1) = 0 := by
  constructor
  · apply MvPolynomial.ext
    intro a
    rw [normalized_coeff, normalized_coeff, dot_scale]
    exact if_congr (by omega) rfl rfl
  · apply MvPolynomial.eq_zero_iff.mpr
    intro a
    rw [normalized_coeff, dot_scale, if_neg (by omega)]

/-- The unnormalized correction L in equation (1). -/
noncomputable def intermediate (P : Poly n K) (u : Weight n) (s : State n K)
    (d : ℤ) (i : Fin n) (e : ℤ) : Laurent n K :=
  normalized (change u i e) (s.mu - offset d e) P

theorem intermediate_coeff (P : Poly n K) (u : Weight n) (s : State n K)
    (d : ℤ) (i : Fin n) (e j : ℤ) (a : Mon n) :
    coeff a (intermediate P u s d i e j) =
      coeff a (normalized u s.mu P (j - jump d e (a i))) := by
  rw [intermediate, normalized_coeff, normalized_coeff, dot_change]
  unfold jump
  exact if_congr (by omega) rfl rfl

/-- The loss computed from the old truncated rows equals the genuine order of L. -/
theorem loss_is_order (i : Fin n) (hs : Valid (terms P) u s) (hb : Bounded (terms P) d)
    (he : -1 ≤ e ∧ e ≤ 1) (hp : d < s.prec) :
    HasOrder (intermediate P u s d i e) (loss d i e s) :=
  normalized_order (step_min i hs hb he hp)

theorem corrected_eq (P : Poly n K) (u : Weight n) (s : State n K)
    (d : ℤ) (i : Fin n) (e j : ℤ) :
    normalized (change u i e) (step d i e s).mu P j =
      intermediate P u s d i e (loss d i e s + j) := by
  rw [intermediate, normalized_apply, normalized_apply]
  simp only [step, Int.add_assoc]

end WScaling.Polynomial

end

section
/-
Pencils over polynomial and Laurent rings. The n original indeterminates
and N² independent rank-one auxiliaries are kept separate.
-/

namespace WScaling.Polynomial
open MvPolynomial
variable {n m N : ℕ} {K : Type} [CommRing K]

abbrev Square (N : ℕ) (K : Type) := Matrix (Fin N) (Fin N) K

noncomputable def pencil (A₀ : Square N K) (A : Fin n → Square N K) : Square N (Poly n K) :=
  Matrix.of (fun p q => entry (A₀ p q) (fun i => A i p q))

noncomputable def pencilExcept (A₀ : Square N K) (A : Fin n → Square N K) (i : Fin n) :
    Square N (Poly n K) :=
  Matrix.of (fun p q => withoutTerm (A₀ p q) (fun j => A j p q) i)

theorem pencil_remove (A₀ : Square N K) (A : Fin n → Square N K) (i : Fin n) :
    pencil A₀ A = pencilExcept A₀ A i + (X i : Poly n K) • (A i).map (C : K →+* Poly n K) := by
  apply Matrix.ext
  intro p q
  exact entry_omit (A₀ p q) (fun j => A j p q) i

theorem pencil_eq (A₀ : Square N K) (A : Fin n → Square N K) :
    pencil A₀ A = A₀.map (C : K →+* Poly n K) + ∑ i, (X i : Poly n K) • (A i).map (C : K →+* Poly n K) := by
  apply Matrix.ext
  intro p q
  simp [pencil, entry, Matrix.sum_apply]

/-- A separate rank-one coefficient for every ordered pair of indices. -/
def unitCoeff (i : Fin (N*N)) : Square N K :=
  Matrix.of fun p q => if finProdFinEquiv (p,q) = i then 1 else 0

theorem unit_factored (i : Fin (N*N)) :
    ∃ U : Matrix (Fin N) (Fin 1) K, ∃ V : Matrix (Fin 1) (Fin N) K,
      unitCoeff i = U * V := by
  obtain ⟨⟨a,b⟩, rfl⟩ := (finProdFinEquiv (m := N) (n := N)).surjective i
  refine ⟨Matrix.of (fun p _ => if p = a then 1 else 0),
    Matrix.of (fun _ q => if q = b then 1 else 0), ?_⟩
  apply Matrix.ext
  intro p q
  by_cases hp : p = a <;> by_cases hq : q = b <;>
    simp [Matrix.mul_apply, unitCoeff, hp, hq]

def augment (A : Fin n → Square N K) : Fin (n+N*N) → Square N K :=
  appendFun A unitCoeff

def freeValues (n : ℕ) (A₀ T : Square N K) : Fin (n+N*N) → K :=
  appendFun (fun _ : Fin n => 0) (fun i : Fin (N*N) =>
    let e : Fin N × Fin N := finProdFinEquiv.symm i
    T e.1 e.2 - A₀ e.1 e.2)

/-- With the original variables zero, every target matrix is attained. -/
theorem free_specialize (A₀ T : Square N K) (A : Fin n → Square N K) :
    Matrix.of (fun p q => A₀ p q + ∑ i, freeValues n A₀ T i * augment A i p q) = T := by
  apply Matrix.ext
  intro p q
  rw [Matrix.of_apply, Fin.sum_univ_add]
  simp [freeValues, augment, appendFun, unitCoeff]
  have h := (finProdFinEquiv (m := N) (n := N)).symm_apply_apply (p,q)
  have h₁ : (finProdFinEquiv (p,q)).divNat = p := congrArg Prod.fst h
  have h₂ : (finProdFinEquiv (p,q)).modNat = q := congrArg Prod.snd h
  rw [h₁, h₂, add_comm, sub_add_cancel]

def affine (A₀ : Square N K) (A : Fin n → Square N K) (v : Fin n → K) : Square N K :=
  Matrix.of (fun p q => A₀ p q + ∑ i, v i * A i p q)

noncomputable def weightedPencil (A₀ : Square N K) (A : Fin n → Square N K)
    (w : Weight n) : Square N (Laurent n K) :=
  Matrix.of fun p q => AddMonoidAlgebra.single 0 (C (A₀ p q)) +
      ∑ i, AddMonoidAlgebra.single (w i) (X i * C (A i p q))

theorem weight_pencil (A₀ : Square N K) (A : Fin n → Square N K) (w : Weight n) :
    (pencil A₀ A).map (weight w) = weightedPencil A₀ A w := by
  apply Matrix.ext
  intro p q
  simp only [Matrix.map_apply, pencil, weightedPencil, Matrix.of_apply, entry, map_sum,
    map_add, map_mul, weight_X, weight_C, AddMonoidAlgebra.single_mul_single, add_zero]

theorem eval_pencil (A₀ : Square N K) (A : Fin n → Square N K) (v : Fin n → K) :
    (pencil A₀ A).map (MvPolynomial.eval v) = affine A₀ A v := by
  apply Matrix.ext
  intro p q
  exact eval_entry (A₀ p q) (fun i => A i p q) v

theorem project_pencil (A₀ : Square N K) (A : Fin n → Square N K) (E : Fin m → Square N K) :
    (pencil A₀ (appendFun A E)).map (project m) = pencil A₀ A := by
  apply Matrix.ext
  intro p q
  have he : (fun i => appendFun A E i p q) =
      appendFun (fun i => A i p q) (fun i => E i p q) := by
    funext i
    cases i using Fin.addCases <;> simp [appendFun]
  change project m (entry (A₀ p q) (fun i => appendFun A E i p q)) =
    entry (A₀ p q) (fun i => A i p q)
  rw [he, project_entry]

end WScaling.Polynomial

end

/-
Interpret the signed-weight state over a valued field. The full profile
is an actual evaluation at T, given by a multivariate substitution.
The exponent shift and all coefficients match the support semantics.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial

variable {K : Type} [Field K] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {n d : ℕ} {T : K} {F : Poly n K} {p : Weight n} {μ a : ℤ}

def reweight (T : K) (p : Weight n) : Poly n K →+* Poly n K :=
  eval₂Hom C (fun j => C (T ^ p j) * X j)

def profile (T : K) (p : Weight n) (μ : ℤ) (F : Poly n K) : Poly n K :=
  C (T ^ (-μ)) * reweight T p F

theorem product_powers {M : Type*} (hT : T ≠ 0) (s : Finset M) (b : M → ℤ) :
    ∏ i ∈ s, T ^ b i = T ^ (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add₀ hT]

theorem reweight_monomial (hT : T ≠ 0) (p : Weight n) (b : Mon n) (c : K) :
    reweight T p (monomial b c) = C (T ^ dot p b) * monomial b c := by
  rw [reweight,eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp),
    monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  simp only [mul_pow,Finset.prod_mul_distrib,← map_pow,← map_prod]
  have he : ∏ j, (T ^ p j) ^ b j = T ^ dot p b := by
    rw [dot_sum,← product_powers hT]
    apply Finset.prod_congr rfl
    intro j _
    rw [zpow_mul,zpow_natCast]
  rw [he,mul_left_comm]

theorem profile_coeff (hT : T ≠ 0) (p : Weight n) (μ : ℤ) (F : Poly n K) (b : Mon n) :
    coeff b (profile T p μ F) = T ^ (dot p b - μ) * coeff b F := by
  rw [profile,coeff_C_mul]
  conv_lhs => rw [F.as_sum,map_sum,coeff_sum]
  rw [Finset.sum_eq_single b]
  · rw [reweight_monomial hT,coeff_C_mul,coeff_monomial,if_pos rfl,
      sub_eq_neg_add,zpow_add₀ hT,mul_assoc]
  · intro a _ ha
    rw [reweight_monomial hT,coeff_C_mul,coeff_monomial,if_neg ha,mul_zero]
  · intro hb
    simp [notMem_support_iff.mp hb]

theorem profile_degree (hT : T ≠ 0) (p : Weight n) (μ : ℤ) (F : Poly n K) (j : Fin n) :
    degreeOf j (profile T p μ F) ≤ degreeOf j F := by
  apply degreeOf_le_iff.mpr
  intro b hb
  apply monomial_le_degreeOf j
  rw [mem_support_iff] at hb ⊢
  rw [profile_coeff hT] at hb
  exact right_ne_zero_of_mul hb

def ConstantCoeffs (u : Valuation K Γ) (F : Poly n K) : Prop :=
  ∀ b ∈ F.support, u (coeff b F) = 1

theorem profile_norm (u : Valuation K Γ) (hT : T ≠ 0) (ht : u T < 1)
    (hc : ConstantCoeffs u F) (hm : IsMin (terms F) p (μ+a)) :
    (Gauge.ofVal u).gauss (profile T p μ F) = u T ^ a := by
  apply le_antisymm
  · apply (Gauge.ofVal u).gauss_le.mpr
    intro b
    rw [profile_coeff hT,Gauge.ofVal_apply]
    by_cases hb : b ∈ F.support
    · rw [u.map_mul,hc b hb,mul_one,map_zpow₀]
      apply (zpow_le_zpow_iff_right_of_lt_one₀ (u.pos_iff.mpr hT) ht).mpr
      have hv : μ+a ≤ dot p b := hm.1 _ (terms_mem.mpr ⟨b,hb,rfl⟩)
      omega
    · rw [notMem_support_iff.mp hb,mul_zero,u.map_zero]
      exact zero_le'
  · obtain ⟨x,hx,hv⟩ := hm.2
    obtain ⟨b,hb,rfl⟩ := terms_mem.mp hx
    change dot p b = μ+a at hv
    have h := (Gauge.ofVal u).coeff_le (profile T p μ F) b
    rw [profile_coeff hT,Gauge.ofVal_apply,u.map_mul,hc b hb,mul_one,
      show dot p b - μ = a by omega,map_zpow₀] at h
    exact h

theorem valid_norm (u : Valuation K Γ) (hT : T ≠ 0) (ht : u T < 1)
    (hc : ConstantCoeffs u F) {s : State n K} (hs : Valid (terms F) p s) :
    (Gauge.ofVal u).gauss (profile T p s.mu F) = 1 := by
  have hm : IsMin (terms F) p (s.mu+0) := by rw [add_zero]; exact hs.1
  rw [profile_norm u hT ht hc hm,zpow_zero]

end WScaling.Change

end

section
/-
Rank factorization and the linear-image claim in the reduced auxiliary
matrix construction. The size of a full-rank factorization is obtained
from a basis of the column space.
-/

namespace WScaling.Polynomial
open Module
variable {a b c N r : ℕ} {K : Type} [Field K]

noncomputable def columns (A : Matrix (Fin a) (Fin b) K) :
    Submodule K (Fin a → K) := Submodule.span K (Set.range A.col)

noncomputable def width (A : Matrix (Fin a) (Fin b) K) : ℕ := finrank K (columns A)

theorem factor_width (A : Matrix (Fin a) (Fin b) K) :
    ∃ U : Matrix (Fin a) (Fin (width A)) K,
    ∃ V : Matrix (Fin (width A)) (Fin b) K, A = U * V := by
  let B := finBasis K (columns A)
  let z : Fin b → columns A := fun j => ⟨A.col j, Submodule.subset_span ⟨j,rfl⟩⟩
  let U : Matrix (Fin a) (Fin (width A)) K := Matrix.of fun i k => (B k).val i
  let V : Matrix (Fin (width A)) (Fin b) K := Matrix.of fun k j => B.repr (z j) k
  refine ⟨U,V,?_⟩
  apply Matrix.ext
  intro i j
  have h := congrArg (fun y : columns A => y.val i) (B.sum_repr (z j))
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h
  rw [Matrix.mul_apply]
  exact h.symm.trans (Finset.sum_congr rfl (by intro t _; exact mul_comm _ _))

end WScaling.Polynomial

end

/-
The affine map used in the center proof on exactly the same signed
commands, offsets, loss and precision as the binary-scaling kernel.
Includes the zero digit and the negative digit.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial

variable {K : Type} [Field K] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {n d : ℕ} {T : K} {F : Poly n K} {p : Weight n} {μ a ε : ℤ} {s : State n K}

def denominator (T : K) (ε : ℤ) := if ε < 0 then T else 1
def numerator (T : K) (ε : ℤ) := if 0 < ε then T else 1

theorem fraction_eq (hT : T ≠ 0) (hε : -1 ≤ ε ∧ ε ≤ 1) :
    numerator T ε = denominator T ε * T ^ ε := by
  have he : ε = -1 ∨ ε = 0 ∨ ε = 1 := by omega
  rcases he with rfl|rfl|rfl <;> simp [numerator,denominator,hT]

theorem denominator_offset (T : K) (ε : ℤ) (d : ℕ) :
    (denominator T ε) ^ d = T ^ offset (d : ℤ) ε := by
  unfold denominator offset
  split <;> simp

def den (u : Valuation K Γ) (T : K) (ht : u T < 1) (ε : ℤ) : u.integer :=
  ⟨denominator T ε,by
    rw [u.mem_integer_iff,denominator]
    split
    · exact ht.le
    · exact u.map_one.le⟩

def num (u : Valuation K Γ) (T : K) (ht : u T < 1) (ε : ℤ) : u.integer :=
  ⟨numerator T ε,by
    rw [u.mem_integer_iff,numerator]
    split
    · exact ht.le
    · exact u.map_one.le⟩

theorem scale_reweight (hT : T ≠ 0) (p : Weight n) (i : Fin n) (ε : ℤ) :
    (scaleAxis i (T ^ ε)).comp (reweight T p) = reweight T (change p i ε) := by
  apply MvPolynomial.ringHom_ext <;> intro j
  · simp only [scaleAxis,reweight,RingHom.comp_apply,eval₂Hom_C]
  · simp only [scaleAxis,reweight,RingHom.comp_apply,eval₂Hom_X',map_mul,eval₂Hom_C,change]
    split
    · subst j
      rw [zpow_add₀ hT,map_mul,mul_assoc]
    · rfl

def before (d : ℕ) (i : Fin n) (ε : ℤ) (T : K) (p : Weight n) (s : State n K) (F : Poly n K) :=
  digit d i (denominator T ε) (T ^ ε) (profile T p s.mu F)

def after (d : ℕ) (i : Fin n) (ε : ℤ) (T : K) (p : Weight n) (s : State n K) (F : Poly n K) :=
  profile T (change p i ε) (step d i ε s).mu F

theorem before_eq (hT : T ≠ 0) (d : ℕ) (i : Fin n) (ε : ℤ)
    (p : Weight n) (s : State n K) (F : Poly n K) :
    before d i ε T p s F = profile T (change p i ε) (s.mu - offset d ε) F := by
  rw [before,digit,profile,map_mul,← RingHom.comp_apply (scaleAxis i (T ^ ε)) (reweight T p),
    scale_reweight hT,denominator_offset]
  have he : scaleAxis i (T ^ ε) (C (T ^ (-s.mu))) = C (T ^ (-s.mu)) := eval₂Hom_C _ _ _
  rw [he,← mul_assoc,← map_mul,← zpow_add₀ hT,profile]
  congr 3
  omega

theorem after_eq (hT : T ≠ 0) (d : ℕ) (i : Fin n) (ε : ℤ)
    (p : Weight n) (s : State n K) (F : Poly n K) :
    after d i ε T p s F = C (T ^ (-loss d i ε s)) * before d i ε T p s F := by
  rw [after,before_eq hT,profile,profile,← mul_assoc,← map_mul,← zpow_add₀ hT]
  simp only [step]
  congr 3
  omega

theorem remaining_eq (hT : T ≠ 0) (d : ℕ) (i : Fin n) (ε : ℤ) (s : State n K) :
    T ^ (-loss d i ε s) * T ^ s.prec = T ^ (step d i ε s).prec := by
  rw [← zpow_add₀ hT]
  congr 1
  simp only [step]
  omega

theorem after_norm (u : Valuation K Γ) (hT : T ≠ 0) (ht : u T < 1)
    (hc : ConstantCoeffs u F) (hs : Valid (terms F) p s) (hd : ∀ i, degreeOf i F ≤ d)
    (i : Fin n) (hε : -1 ≤ ε ∧ ε ≤ 1) (hp : (d : ℤ) < s.prec) :
    (Gauge.ofVal u).gauss (after d i ε T p s F) = 1 :=
  valid_norm u hT ht hc (step_valid i hs (terms_bounded hd) hε hp)

end WScaling.Change

end

section
/-
Determinants before and after setting the auxiliary variables to zero,
specializing to an arbitrary numerical target, and applying Laurent weights.
The total-degree estimate follows from the Leibniz formula.
-/

namespace WScaling.Polynomial
open MvPolynomial
variable {n m d r N : ℕ} {K : Type} [CommRing K] {I : Type} [Fintype I] [DecidableEq I]

theorem det_column_degree (i : Fin n) (M : Matrix I I (Poly n K))
    (c : I → ℕ) (h : ∀ a b, degreeOf i (M a b) ≤ c b) :
    degreeOf i M.det ≤ ∑ b, c b := by
  rw [Matrix.det_apply']
  simpa only [map_intCast] using
    leibniz_individual i (fun σ : Equiv.Perm I => ((Equiv.Perm.sign σ : ℤ) : K))
      (fun σ j => M (σ j) j) c (fun σ j => h (σ j) j)

theorem det_column_total (M : Matrix I I (Poly n K))
    (c : I → ℕ) (h : ∀ a b, (M a b).totalDegree ≤ c b) :
    M.det.totalDegree ≤ ∑ b, c b := by
  rw [Matrix.det_apply']
  simpa only [map_intCast] using
    leibniz_total (fun σ : Equiv.Perm I => ((Equiv.Perm.sign σ : ℤ) : K))
      (fun σ j => M (σ j) j) c (fun σ j => h (σ j) j)

theorem pencil_total [Nontrivial K] (A₀ : Square N K) (A : Fin n → Square N K) :
    (pencil A₀ A).det.totalDegree ≤ N := by
  have he : (∑ _ : Fin N, (1 : ℕ)) = N := by simp
  apply le_trans _ he.le
  exact det_column_total (pencil A₀ A) (fun _ => 1)
    (fun p q => entry_total (A₀ p q) (fun i => A i p q))

theorem project_pencil_det (A₀ : Square N K) (A : Fin n → Square N K)
    (E : Fin m → Square N K) :
    project m (pencil A₀ (appendFun A E)).det = (pencil A₀ A).det := by
  rw [AlgHom.map_det]
  exact congrArg Matrix.det (project_pencil A₀ A E)

theorem eval_pencil_det (A₀ : Square N K) (A : Fin n → Square N K) (v : Fin n → K) :
    MvPolynomial.eval v (pencil A₀ A).det = (affine A₀ A v).det := by
  rw [RingHom.map_det]
  exact congrArg Matrix.det (eval_pencil A₀ A v)

theorem weight_pencil_det (A₀ : Square N K) (A : Fin n → Square N K) (w : Weight n) :
    weight w (pencil A₀ A).det = (weightedPencil A₀ A w).det := by
  rw [RingHom.map_det]
  exact congrArg Matrix.det (weight_pencil A₀ A w)

theorem augmented_nonzero [Nontrivial K] (A₀ : Square N K) (A : Fin n → Square N K) :
    (pencil A₀ (augment A)).det ≠ 0 := by
  intro he
  have h := eval_pencil_det A₀ (augment A) (freeValues n A₀ 1)
  rw [he, map_zero, affine, free_specialize, Matrix.det_one] at h
  exact zero_ne_one h

end WScaling.Polynomial

end

/-
A signed command, with the global Gauss chart and the chart selected by
the old test search. No assumption on the new tests or on the loss is
made. This is the numerical part of §31, including computation of a.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial

variable {K : Type} [Field K] {Γ R I J L : Type*} [CommRing R]
    [LinearOrderedCommGroupWithZero Γ] {u : Valuation K Γ}
    {n d : ℕ} {T : K} {F : Poly n K} {p : Weight n} {s : State n K}
    {ε : ℤ} {w : Gauge R Γ} {ψ : K →+* R} {z : Fin n → R}

structure Stage (u : Valuation K Γ) (T : K) (F : Poly n K)
    (p : Weight n) (s : State n K) (d : ℕ) : Prop where
  nz : T ≠ 0
  small : u T < 1
  base : ConstantCoeffs u F
  valid : Valid (terms F) p s
  degree : ∀ i, degreeOf i F ≤ d
  margin : (d : ℤ) < s.prec

theorem Stage.positive (h : Stage u T F p s d) : 0 < u T := u.pos_iff.mpr h.nz

theorem Stage.old_norm (h : Stage u T F p s d) :
    (Gauge.ofVal u).gauss (profile T p s.mu F) = 1 :=
  valid_norm u h.nz h.small h.base h.valid

theorem Stage.margin_radius (h : Stage u T F p s d) :
    u (T ^ s.prec) < 1 := by
  rw [map_zpow₀]
  exact (zpow_lt_zpow_iff_right_of_lt_one₀ h.positive h.small).mpr
    (show (0:ℤ) < s.prec from lt_of_le_of_lt (Int.natCast_nonneg _) h.margin)
    |>.trans_eq (zpow_zero _)

theorem Stage.correction_radius (h : Stage u T F p s d) (i : Fin n)
    (hε : -1 ≤ ε ∧ ε ≤ 1) : u (T ^ (step d i ε s).prec) < 1 := by
  have hb := loss_bounds i h.valid (terms_bounded h.degree) hε h.margin
  have hp : 0 < (step d i ε s).prec := by
    have := h.margin
    simp only [step]
    omega
  rw [map_zpow₀]
  exact ((zpow_lt_zpow_iff_right_of_lt_one₀ h.positive h.small).mpr hp).trans_eq (zpow_zero _)

theorem Stage.corrected (h : Stage u T F p s d) (i : Fin n)
    (hε : -1 ≤ ε ∧ ε ≤ 1) : (Gauge.ofVal u).gauss (after d i ε T p s F) = 1 :=
  after_norm u h.nz h.small h.base h.valid h.degree i hε h.margin

variable [Fintype I] {e : I → Fin n} {σ : Fin n → Option I}

def OldTests (u : Valuation K Γ) (T : K) (F : Poly n K)
    (p : Weight n) (s : State n K) (d : ℕ) (e : I → Fin n) (σ : Fin n → Option I)
    (w : Gauge R Γ) (ψ : K →+* R) (z : Fin n → R) : Prop :=
  Matches ((Gauge.ofVal u).poly (Fin n)) C
    (chartData (box I d) e σ C X (profile T p s.mu F)) w ψ
    (chartData (box I d) e σ ψ z (profile T p s.mu F)) (T ^ s.prec)

structure Selected (u : Valuation K Γ) (T : K) (F : Poly n K)
    (p : Weight n) (s : State n K) (d : ℕ) (e : I → Fin n) (σ : Fin n → Option I)
    (w : Gauge R Γ) (ψ : K →+* R) (z : Fin n → R) : Prop where
  stage : Stage u T F p s d
  labels : Labels e σ
  scalar : ∀ a, w (ψ a) = u a
  integral : ∀ m, w (z m) ≤ 1
  old : OldTests u T F p s d e σ w ψ z

theorem Selected.pair (h : Selected u T F p s d e σ w ψ z) :
    Pair (Gauge.ofVal u) (profile T p s.mu F) d e σ ((Gauge.ofVal u).poly (Fin n))
      C X w ψ z (T ^ s.prec) :=
  ⟨h.labels,fun i => (profile_degree h.stage.nz _ _ _ (e i)).trans (h.stage.degree _),
    h.stage.old_norm.le,(Gauge.ofVal u).gauss_C,h.scalar,(Gauge.ofVal u).gauss_X,h.integral,
    h.stage.margin_radius.le,h.old⟩

variable [DecidableEq I] [Nontrivial R]

/-- The normalized output, including its full new noise radius. -/
theorem Selected.move (h : Selected u T F p s d e σ w ψ z)
    (ρ : I → Option J) (i : I) (hε : -1 ≤ ε ∧ ε ≤ 1) (b : L → J →₀ ℕ) :
    Matches ((Gauge.ofVal u).poly (Fin n)) C
      (observe C X (restrict σ ρ) (after d (e i) ε T p s F) b)
      w ψ (observe ψ z (restrict σ ρ) (after d (e i) ε T p s F) b)
      (T ^ (step d (e i) ε s).prec) := by
  have he : u.integer.subtype (num u T h.stage.small ε) =
      u.integer.subtype (den u T h.stage.small ε) * T ^ ε := fraction_eq h.stage.nz hε
  rw [after_eq h.stage.nz,← remaining_eq h.stage.nz]
  exact h.pair.move u.integer.subtype (fun a => a.property) ρ i _ _ _ he _ b

theorem Selected.unit_value (h : Selected u T F p s d e σ w ψ z)
    (i : I) (hε : -1 ≤ ε ∧ ε ≤ 1) :
    w (eval₂Hom ψ z (after d (e i) ε T p s F)) = 1 := by
  let ρ : I → Option I := fun _ => none
  have ht := h.stage.correction_radius (e i) hε
  have hm := h.move ρ i hε (fun _ : Unit => 0)
  have hv := hm.coordinate ()
  simp only [observe,chart_value,generic_value,Gauge.poly_apply,Gauge.gauss_C,
    h.stage.corrected _ hε,h.scalar,Gauge.ofVal_apply] at hv
  exact (hv ht ht).symm

end WScaling.Change

end

section
/-
Individual degree via a Schur complement. The selected variable is confined
to r columns of a larger matrix. The statement is valid over a nontrivial
commutative ring for a supplied inner-dimension-r factorization.
-/

namespace WScaling.Polynomial
open MvPolynomial
variable {n m d r N : ℕ}

section Ring
variable {K : Type} [CommRing K]

theorem pencil_factored [Nontrivial K] (A₀ : Square N K) (A : Fin n → Square N K)
    (i : Fin n) (U : Matrix (Fin N) (Fin r) K) (V : Matrix (Fin r) (Fin N) K)
    (ha : A i = U * V) : degreeOf i (pencil A₀ A).det ≤ r := by
  let P := pencilExcept A₀ A i
  let B := -((X i : Poly n K) • U.map (C : K →+* Poly n K))
  let E := V.map (C : K →+* Poly n K)
  have hdet : (Matrix.fromBlocks P B E 1).det = (pencil A₀ A).det := by
    rw [Matrix.det_fromBlocks_one₂₂, pencil_remove A₀ A i, ha, Matrix.map_mul]
    dsimp only [P, B, E]
    rw [Matrix.neg_mul, Matrix.smul_mul, sub_neg_eq_add]
  let c : Fin N ⊕ Fin r → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
  have hc : ∑ j, c j = r := by simp [c, Fintype.sum_sum_type]
  rw [← hdet]
  apply le_trans _ hc.le
  apply det_column_degree
  intro a b
  cases a with
  | inl p =>
    cases b with
    | inl q => exact omit_degree (A₀ p q) (fun j => A j p q) i
    | inr q =>
      simp only [Matrix.fromBlocks_apply₁₂, B, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.map_apply, smul_eq_mul, degreeOf_neg, c, Sum.elim_inr]
      apply (degreeOf_mul_C_le _ _ _).trans
      simp [degreeOf_X]
  | inr p =>
    cases b with
    | inl q => simp [E, c]
    | inr q =>
      by_cases h : p = q <;> simp [c, h]

end Ring

section Field
variable {K : Type} [Field K]

theorem pencil_width (A₀ : Square N K) (A : Fin n → Square N K) (i : Fin n) :
    degreeOf i (pencil A₀ A).det ≤ width (A i) := by
  obtain ⟨U, V, h⟩ := factor_width (A i)
  exact pencil_factored A₀ A i U V h

theorem augmented_degree (A₀ : Square N K) (A : Fin n → Square N K)
    (h : ∀ i, width (A i) ≤ d) (j : Fin (n+N*N)) :
    degreeOf j (pencil A₀ (augment A)).det ≤ max 1 d := by
  cases j using Fin.addCases with
  | left i =>
    apply (pencil_width _ _ _).trans
    simp only [augment, appendFun, Fin.addCases_left]
    exact (h i).trans (le_max_right _ _)
  | right i =>
    obtain ⟨U, V, he⟩ := unit_factored (K := K) i
    have hfac : augment A (Fin.natAdd n i) = U * V := by
      simpa only [augment, appendFun, Fin.addCases_right] using he
    exact (pencil_factored A₀ (augment A) _ U V hfac).trans (le_max_left _ _)

end Field
end WScaling.Polynomial

end

/-
Compatibility with the parent Gauss and nested-test modules. The one
hypothesis in the transfer theorem is a finite-dimensional comparison of
old test values. This file includes the coefficient degree and integrality
bounds for those actual input tables.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial
open Weighted.Gauss

variable {K Γ k U V I : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {t : K}

theorem gauss_noisy (u : Valuation K Γ) (Y : I → MvPolynomial U K) (t : K)
    (f : MvPolynomial I K) :
    disc ((Gauge.ofVal u).poly U) C Y t f =
      Weighted.Gauss.norm u (aeval (Weighted.Gauss.noisy Y t) f) := by
  rw [disc,← Gauge.flat_eq,flat_noise]
  rfl

theorem gauss_sub_data (δ : U → MvPolynomial V u.integer)
    (σ : U → Option I) (e : I → U) (G : MvPolynomial U K) (B : Finset (I →₀ ℕ)) :
    sub δ ∘ chartData B e σ C X G = chartData B e σ C (inc u V ∘ δ) G := by
  have hf : (sub δ).toRingHom.comp C = C := by
    apply RingHom.ext
    intro a
    exact sub_C δ a
  have hx : (sub δ).toRingHom ∘ X = inc u V ∘ δ := by
    funext m
    simp [sub]
  exact (data_natural (sub δ).toRingHom hf X σ e G B).trans (by rw [hx])

theorem gauss_nested [Fintype I] [Finite V] (r : Data u k)
    (Y : I → MvPolynomial U K) (δ : U → MvPolynomial V u.integer)
    (ht : t ≠ 0) {d B : ℕ} (hr : 1 ≤ Fintype.card I) (hd : 1 ≤ d)
    (hb : Weighted.Chart.testDegree (Fintype.card I) d ≤ B)
    (h : ∀ j i, degreeOf j (sub δ (Y i)) ≤ d)
    (he : ∀ f : MvPolynomial I K, f.totalDegree ≤ B →
      Weighted.Gauss.norm u (aeval (Weighted.Gauss.noisy (sub δ ∘ Y) t) f) =
      Weighted.Gauss.norm u (aeval (Weighted.Gauss.noisy Y t) f)) :
    Matches ((Gauge.ofVal u).poly U) C Y ((Gauge.ofVal u).poly V) C (sub δ ∘ Y) t := by
  intro f
  rw [gauss_noisy,gauss_noisy]
  exact (r.nested_noisy Y δ ht hr hd hb h he f).symm

variable {n d : ℕ} {T : K} {F : Poly n K} {p : Weight n} {s : State n K}
    [Fintype I] {e : I → Fin n} {σ : Fin n → Option I}

def oldTuple (T : K) (F : Poly n K) (p : Weight n) (s : State n K)
    (d : ℕ) (e : I → Fin n) (σ : Fin n → Option I) :=
  chartData (box I d) e σ C X (profile T p s.mu F)

theorem Stage.bounded_selected (h : Stage u T F p s d) (r : Data u k)
    (hσ : Labels e σ) (δ : Fin n → Poly n u.integer) (hx : Axes (inc u (Fin n) ∘ δ))
    {B : ℕ} (hd : 1 ≤ d) (hb : Weighted.Chart.testDegree (Fintype.card (RawVars (box I d))) d ≤ B)
    (he : ∀ f : MvPolynomial (RawVars (box I d)) K, f.totalDegree ≤ B →
      Weighted.Gauss.norm u (aeval (Weighted.Gauss.noisy (sub δ ∘ oldTuple T F p s d e σ) (T ^ s.prec)) f) =
      Weighted.Gauss.norm u (aeval (Weighted.Gauss.noisy (oldTuple T F p s d e σ) (T ^ s.prec)) f)) :
    Selected u T F p s d e σ ((Gauge.ofVal u).poly (Fin n)) C (inc u (Fin n) ∘ δ) := by
  refine ⟨h,hσ,(Gauge.ofVal u).gauss_C,fun i => integral (δ i),?_⟩
  have hr : 1 ≤ Fintype.card (RawVars (box I d)) := Fintype.card_pos_iff.mpr
    ⟨Sum.inr ⟨0,(mem_box d _).mpr (fun _ => Nat.zero_le _)⟩⟩
  have hdeg : ∀ j i, degreeOf j (sub δ (oldTuple T F p s d e σ i)) ≤ d := by
    change ∀ j i, degreeOf j ((sub δ ∘ oldTuple T F p s d e σ) i) ≤ d
    rw [oldTuple,gauss_sub_data]
    exact hx.data_bound σ e _ _ hd
      (fun m => (profile_degree h.nz _ _ _ _).trans (h.degree m))
  have hm := gauss_nested r _ δ (zpow_ne_zero _ h.nz) hr hd hb hdeg he
  rw [oldTuple,gauss_sub_data] at hm
  exact hm

end WScaling.Change

end
