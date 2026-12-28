import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import WeightedEdmonds.Local.Jets

/-!
# The exact, untruncated center slice

The solver sees only the truncated slice. To connect its input conditions
to the determinant identities, specialize the external parameter of the
untruncated line to zero while leaving the independent noise untouched.
-/

noncomputable section

namespace WSlope

open Polynomial

variable {P d : Nat} {σ ι K : Type} [CommRing K]

def fullSlice (slice : Slice P σ K) (D : σ → Tail K) (x : σ) : Polynomial K :=
  (∑ b, C (slice b x) * X ^ b.val) + X ^ P * (D x).map constantCoeff

def evalSlice (P : Nat) (h : σ → Polynomial K) : Test σ K →+* Curve σ K :=
  MvPolynomial.eval₂Hom (C.comp MvPolynomial.C)
    (fun x => (h x).map MvPolynomial.C + X ^ P * C (MvPolynomial.X x))

@[simp] theorem center_tail (a : Tail K) :
    centerMap (liftTail a : Plane σ K) = (a.map constantCoeff).map MvPolynomial.C := by
  apply Polynomial.ext
  intro k
  change ((a.map (mapRingHom MvPolynomial.C)).map constantCoeff).coeff k = _
  rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_map]
  change ((a.coeff k).map MvPolynomial.C).coeff 0 = _
  rw [Polynomial.coeff_map]
  rfl

theorem center_exactTable (slice : Slice P σ K) (H : Table P d (σ → K))
    (D : σ → Tail K) (f : Test σ K) :
    centerMap (exactTable slice H D f) = evalSlice P (fullSlice slice D) f := by
  unfold exactTable evalSlice
  rw [MvPolynomial.map_eval₂Hom]
  apply MvPolynomial.eval₂Hom_congr _ _ rfl
  · exact RingHom.ext center_scalar
  · funext x
    have hz : ∀ j : Pos P d, (0 : Curve σ K) ^ deg j = 0 :=
      fun j => zero_pow (Nat.ne_of_gt (deg_pos j))
    simp only [body, fullSlice, map_add, map_mul, map_pow, map_sum,
      center_X, center_external, center_scalar, center_tail, center_noise,
      Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, hz, mul_zero, Finset.sum_const_zero, add_zero]

theorem exactReduced_slice (slice : Slice P σ K) (H : Table P d (σ → K))
    (D : σ → Tail K) (f : ι → Test σ K) (e : ι → Nat) (a : ι) :
    exactReduced slice H D f e a = (evalSlice P (fullSlice slice D) (f a)).coeff (e a) := by
  rw [← center_exactTable slice H D (f a)]
  change _ = ((exactTable slice H D (f a)).map constantCoeff).coeff (e a)
  rw [Polynomial.coeff_map]
  rfl

end WSlope

end

/-!
# Supplying only the observed rows

A partial row table contains no data in any missing coordinate.
-/

noncomputable section

namespace WSlope

variable {P d : Nat} {σ ι K : Type}
variable (known : σ → Prop) [DecidablePred known]

abbrev PartialRows (P d : Nat) (K : Type) := Table P d ({x // known x} → K)

def restrictRows (H : Table P d (σ → K)) : PartialRows known P d K :=
  fun i x => H i x.val

def pad [Zero K] (R : PartialRows known P d K) : Table P d (σ → K) :=
  fun i x => if h : known x then R i ⟨x,h⟩ else 0

theorem pad_agrees [AddCommGroup K] (H : Table P d (σ → K)) :
    Agrees known (pad known (restrictRows known H)) H := by
  intro i x hx
  rw [pad, dif_pos hx]
  rfl

end WSlope

end

/-!
# Individual-degree bounds after noisy substitution

The polynomial in U obtained at any scalar coefficient of f(h+t^P U)
has every individual degree bounded by the corresponding degree of f.
The zero-noise coefficient vanishes whenever f(h)=0 exactly.
-/

noncomputable section

namespace WSlope

open MvPolynomial

variable {σ K : Type} [Field K]

def DegreeBound (i : σ) (a : Nat) (q : Curve σ K) : Prop :=
  ∀ e, degreeOf i (q.coeff e) ≤ a

namespace DegreeBound

variable {i : σ} {a b : Nat} {p q : Curve σ K}

theorem mono (hp : DegreeBound i a p) (h : a ≤ b) : DegreeBound i b p :=
  fun e => (hp e).trans h

theorem add (hp : DegreeBound i a p) (hq : DegreeBound i a q) :
    DegreeBound i a (p+q) := by
  intro e
  rw [Polynomial.coeff_add]
  exact (degreeOf_add_le i _ _).trans (max_le (hp e) (hq e))

theorem mul (hp : DegreeBound i a p) (hq : DegreeBound i b q) :
    DegreeBound i (a+b) (p*q) := by
  intro e
  rw [Polynomial.coeff_mul]
  apply (degreeOf_sum_le i _ _).trans
  apply Finset.sup_le
  intro d _
  exact (degreeOf_mul_le i _ _).trans (Nat.add_le_add (hp _) (hq _))

theorem one (K : Type) [Field K] (i : σ) : DegreeBound i 0 (1 : Curve σ K) := by
  intro e
  rw [Polynomial.coeff_one]
  split <;> simp

theorem pow (hp : DegreeBound i a p) (n : Nat) :
    DegreeBound i (n*a) (p^n) := by
  induction n with
  | zero =>
      rw [zero_mul, pow_zero]
      exact one K i
  | succ n ih =>
      rw [Nat.succ_mul, pow_succ]
      exact ih.mul hp

theorem prod {α : Type} (s : Finset α) (a : α → Nat) (f : α → Curve σ K)
    (h : ∀ j, DegreeBound i (a j) (f j)) :
    DegreeBound i (∑ j ∈ s, a j) (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.prod_empty]
      exact one K i
  | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj]
      exact (h j).mul ih

theorem sum {α : Type} (s : Finset α) (f : α → Curve σ K)
    (h : ∀ j ∈ s, DegreeBound i a (f j)) : DegreeBound i a (∑ j ∈ s, f j) := by
  intro e
  rw [Polynomial.finset_sum_coeff]
  apply (degreeOf_sum_le i _ _).trans
  apply Finset.sup_le
  exact fun j hj => h j hj e

end DegreeBound

theorem degree_eval_C (P : Nat) (h : σ → Polynomial K) (i : σ) (c : K) :
    DegreeBound i 0 (evalSlice P h (C c)) := by
  intro e
  rw [evalSlice, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.coeff_C]
  split <;> simp

theorem degree_eval_X [DecidableEq σ] (P : Nat) (h : σ → Polynomial K) (i j : σ) :
    DegreeBound i (if i = j then 1 else 0) (evalSlice P h (X j)) := by
  rw [evalSlice, MvPolynomial.eval₂Hom_X']
  apply DegreeBound.add
  · intro e
    rw [Polynomial.coeff_map, degreeOf_C]
    exact Nat.zero_le _
  · intro e
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
    split
    · rw [one_mul, degreeOf_X]
    · rw [zero_mul, degreeOf_zero]
      exact Nat.zero_le _

theorem degree_eval_monomial (P : Nat) (h : σ → Polynomial K)
    (i : σ) (m : σ →₀ Nat) (c : K) :
    DegreeBound i (m i) (evalSlice P h (monomial m c)) := by
  classical
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
  simp only [map_pow]
  let a := fun j => m j * (if i = j then 1 else 0)
  have hp := DegreeBound.prod m.support a (fun j => (evalSlice P h (X j)) ^ m j)
    (fun j => (degree_eval_X P h i j).pow _)
  apply ((degree_eval_C P h i c).mul hp).mono
  simp only [a, mul_ite, mul_one, mul_zero, zero_add, Finset.sum_ite_eq]
  split <;> simp

theorem degree_evalSlice (P : Nat) (h : σ → Polynomial K)
    (i : σ) (f : Test σ K) : DegreeBound i (degreeOf i f) (evalSlice P h f) := by
  have he : evalSlice P h f =
      ∑ m ∈ f.support, evalSlice P h (monomial m (coeff m f)) := by
    rw [← map_sum, support_sum_monomial_coeff]
  rw [he]
  apply DegreeBound.sum
  intro m hm
  exact (degree_eval_monomial P h i m _).mono (monomial_le_degreeOf i hm)

theorem zero_noise (P : Nat) (h : σ → Polynomial K) (f : Test σ K) :
    (evalSlice P h f).map MvPolynomial.constantCoeff =
      MvPolynomial.eval₂Hom Polynomial.C h f := by
  have he : (Polynomial.mapRingHom MvPolynomial.constantCoeff).comp (evalSlice P h) =
      MvPolynomial.eval₂Hom Polynomial.C h := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [evalSlice]
    · intro i
      simp [evalSlice, Polynomial.map_map, MvPolynomial.constantCoeff_comp_C]
  exact RingHom.congr_fun he f

theorem degree_eval_zero (P : Nat) (h : σ → Polynomial K)
    (f : Test σ K) (e : Nat) (hz : MvPolynomial.eval₂Hom Polynomial.C h f = 0) :
    coeff 0 ((evalSlice P h f).coeff e) = 0 := by
  change MvPolynomial.constantCoeff ((evalSlice P h f).coeff e) = 0
  rw [← Polynomial.coeff_map, zero_noise, hz, Polynomial.coeff_zero]

end WSlope

end

/-!
# Finite matrix implementation of the inverse step

Choose as many rows (test index, noise exponent) as there are missing
coordinates.  The square coefficient minor is computed from the observed
constant term. A unit determinant, or a nonzero determinant over a field,
is a sufficient certificate.  No separate oracle for solving a possibly
inconsistent response is required by the final theorem.
-/

noncomputable section

namespace WSlope

open scoped Matrix

variable {P d : Nat} {σ K ι : Type} [CommRing K] [Fintype σ] [DecidableEq σ]

variable (known : σ → Prop) [DecidablePred known]
    (row : Missing known → ι) (expo : Missing known → σ →₀ Nat)

def matrixSolve (g rhs : ι → Test σ K) : σ → K :=
  fromMissing known ((systemMatrix known row expo g)⁻¹ *ᵥ selectRhs known row expo rhs)

theorem matrixSolve_eq (g : ι → Test σ K)
    (hu : IsUnit (systemMatrix known row expo g).det)
    (v : σ → K) (hv : Supported known v) :
    matrixSolve known row expo g (response g v) = v := by
  unfold matrixSolve
  rw [selected_response known row expo g v hv, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec, from_to_missing known v hv]

theorem matrix_good (g : ι → Test σ K)
    (hu : IsUnit (systemMatrix known row expo g).det) : Good known g := by
  intro v hv hz
  have he := matrixSolve_eq known row expo g hu v hv
  have hh : selectRhs known row expo (response g v) = 0 := by
    funext r
    unfold selectRhs response
    rw [hz, MvPolynomial.coeff_zero]
    rfl
  unfold matrixSolve at he
  rw [hh, Matrix.mulVec_zero] at he
  intro x
  rw [← he]
  simp [fromMissing]

end WSlope

end

/-!
# A finite order bound for nonzero noisy tests

A maximal-total-degree monomial retains its coefficient in the noise
variables, multiplied by precisely the matching power of t. In particular
the order of the noisy test is bounded independently of the height of h.
-/

noncomputable section

namespace WSlope

open MvPolynomial

variable {σ K : Type} [Field K] [Fintype σ]

def mass (m : σ →₀ Nat) := ∑ i, m i

theorem mass_succ (m : σ →₀ Nat) (i : σ) :
    mass (m + Finsupp.single i 1) = mass m + 1 := by
  classical
  simp [mass, Finsupp.single_apply, Finset.sum_add_distrib]

theorem mass_strict {m n : σ →₀ Nat} (hmn : ∀ i, m i ≤ n i)
    (hn : m ≠ n) : mass m < mass n := by
  obtain ⟨j,hj⟩ := Finsupp.ne_iff.mp hn
  exact Finset.sum_lt_sum (fun i _ => hmn i)
    ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hmn j) hj⟩

omit [Fintype σ] in
theorem noise_top_step (P : Nat) (h : σ → Polynomial K)
    (m : σ →₀ Nat) (c : K) (i : σ) (k : Nat) :
    coeff (m + Finsupp.single i 1)
      ((evalSlice P h (monomial (m + Finsupp.single i 1) c)).coeff (k + P)) =
    coeff m ((evalSlice P h (monomial m c)).coeff k) := by
  let p := evalSlice P h (monomial m c)
  have hb : DegreeBound i 0 ((h i).map (C (σ := σ))) := by
    intro e
    rw [Polynomial.coeff_map, degreeOf_C]
  have hz : coeff (m + Finsupp.single i 1)
      ((p * (h i).map C).coeff (k + P)) = 0 := by
    by_contra hn
    have hl := (monomial_le_degreeOf i (mem_support_iff.mpr hn)).trans
      (((degree_eval_monomial P h i m c).mul hb) (k + P))
    simp at hl
  have he : evalSlice P h (X i) = (h i).map C + Polynomial.X ^ P * Polynomial.C (X i) :=
    MvPolynomial.eval₂Hom_X' _ _ _
  rw [monomial_add_single, pow_one, map_mul, he, mul_add, Polynomial.coeff_add,
    coeff_add, hz, zero_add, ← mul_assoc, Polynomial.coeff_mul_C,
    Polynomial.coeff_mul_X_pow, coeff_mul_X]

theorem noise_top (P : Nat) (h : σ → Polynomial K) (m : σ →₀ Nat) (c : K) :
    coeff m ((evalSlice P h (monomial m c)).coeff (mass m * P)) = c := by
  induction m using Finsupp.induction₂ with
  | zero =>
    have he : evalSlice P h (monomial 0 c) = Polynomial.C (C c) :=
      MvPolynomial.eval₂Hom_C _ _ _
    rw [he]
    simp [mass]
  | add_single i b m _ hb0 ih =>
    clear hb0
    induction b with
    | zero => simpa using ih
    | succ b hb =>
      rw [show Finsupp.single i (b+1) =
          (Finsupp.single i b + Finsupp.single i 1 : σ →₀ Nat) from Finsupp.single_add i b 1,
        ← add_assoc, mass_succ, Nat.succ_mul, noise_top_step]
      exact hb

theorem maximal_noise (P : Nat) (h : σ → Polynomial K) (f : Test σ K)
    (m : σ →₀ Nat) (hm : m ∈ f.support)
    (hmax : ∀ n ∈ f.support, mass n ≤ mass m) :
    coeff m ((evalSlice P h f).coeff (mass m * P)) = coeff m f := by
  have he : evalSlice P h f =
      ∑ n ∈ f.support, evalSlice P h (monomial n (coeff n f)) := by
    rw [← map_sum, support_sum_monomial_coeff]
  rw [he, Polynomial.finset_sum_coeff, coeff_sum]
  apply Eq.trans (Finset.sum_eq_single_of_mem m hm ?_)
  · exact noise_top P h m _
  · intro n hn hne
    by_contra hz
    have hle : ∀ i, m i ≤ n i := fun i =>
      (monomial_le_degreeOf i (mem_support_iff.mpr hz)).trans
        (degree_eval_monomial P h i n _ _)
    exact (Nat.not_lt_of_ge (hmax n hn)) (mass_strict hle (Ne.symm hne))

theorem order_bound (P : Nat) (h : σ → Polynomial K) (f : Test σ K) (e D : Nat)
    (hf : f ≠ 0) (hd : ∀ m ∈ f.support, mass m ≤ D)
    (hl : ∀ k, k < e → (evalSlice P h f).coeff k = 0) :
    e ≤ D * P := by
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image f.support mass (support_nonempty.mpr hf)
  have htop := maximal_noise P h f m hm hmax
  by_contra! hlt
  have he : mass m * P < e := (Nat.mul_le_mul_right P (hd m hm)).trans_lt hlt
  rw [hl _ he, coeff_zero] at htop
  exact mem_support_iff.mp hm htop.symm

theorem exact_order_bound {P d : Nat} (slice : Slice P σ K)
    (H : Table P d (σ → K)) (D : σ → Tail K) (f : Test σ K) (e B : Nat)
    (hf : f ≠ 0) (hd : ∀ m ∈ f.support, mass m ≤ B)
    (hl : ∀ k, k < e → (exactTable slice H D f).coeff k = 0) :
    e ≤ B * P := by
  apply order_bound P (fullSlice slice D) f e B hf hd
  intro k hk
  rw [← center_exactTable slice H D f]
  change ((exactTable slice H D f).map Polynomial.constantCoeff).coeff k = 0
  rw [Polynomial.coeff_map, hl k hk, map_zero]

end WSlope

end

/-!
# Exact reconstruction over a polynomial path

A numerical minor at a specializing point remains nonzero along the entire
formal path. There is no requirement that it be invertible in the polynomial
ring or at the endpoint. Adjugate multiplication followed by exact polynomial
division recovers the true polynomial vector before the next update.
-/

noncomputable section

namespace WSlope

open Polynomial
open scoped Matrix

variable {P d : Nat} {σ K ι : Type} [Fintype σ] [DecidableEq σ]
variable (known : σ → Prop) [DecidablePred known]
    (row : Missing known → ι) (expo : Missing known → σ →₀ Nat)

section Specialize

variable [CommRing K] {L : Type} [CommRing L]

theorem map_system_det (h : K →+* L) (g : ι → Test σ K) :
    h (systemMatrix known row expo g).det =
      (systemMatrix known row expo (mapTests h g)).det := by
  rw [RingHom.map_det, map_systemMatrix]

theorem nonzero_system_det (h : K →+* L)
    (slice : Slice P σ K) (f : ι → Test σ K) (e : ι → Nat)
    (hc : (systemMatrix known row expo
      (knownReduced (mapSlice h slice) (mapTests h f) e)).det ≠ 0) :
    (systemMatrix known row expo (knownReduced slice f e)).det ≠ 0 := by
  intro hz
  apply hc
  rw [← map_knownReduced, ← map_system_det, hz, map_zero]

end Specialize

section Path

variable [CommRing K] {L : Type} [CommRing L]
variable (quot : K → K → K)
variable (hquot : ∀ p q, q ≠ 0 → quot (q * p) q = p)

/-- Cramer's rule with exact polynomial division. -/
def pathSolve (g rhs : ι → Test σ K) : σ → K :=
  let M := systemMatrix known row expo g
  let num := M.adjugate *ᵥ selectRhs known row expo rhs
  fromMissing known fun j => quot (num j) M.det

/-- Every numerator is the determinant times the corresponding error. -/
theorem pathNumerators (g : ι → Test σ K) (v : σ → K)
    (hv : Supported known v) :
    (systemMatrix known row expo g).adjugate *ᵥ
      selectRhs known row expo (response g v) =
      (systemMatrix known row expo g).det • toMissing known v := by
  rw [selected_response known row expo g v hv, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]

include hquot in
theorem pathSolve_eq (g : ι → Test σ K)
    (hu : (systemMatrix known row expo g).det ≠ 0)
    (v : σ → K) (hv : Supported known v) :
    pathSolve known row expo quot g (response g v) = v := by
  unfold pathSolve
  simp only [pathNumerators known row expo g v hv, Pi.smul_apply, smul_eq_mul,
    hquot _ _ hu]
  exact from_to_missing known v hv

def runPath (slice : Slice P σ K) (f : ι → Test σ K)
    (e : ι → Nat) (B : Table P d (σ → K)) :
    Table P d (σ → K) :=
  run (corrected (readLine slice f e) (pathSolve known row expo quot)) B

include hquot in
/-- A single numerical certificate works through the formal computation.
The global lower-order guards here are on the untruncated path. -/
theorem runPath_eq (ψ : K →+* L) (slice : Slice P σ K)
    (f : ι → Test σ K) (e : ι → Nat)
    (B H : Table P d (σ → K)) (D : σ → Tail K)
    (h : ∀ r k, k < e r → (exactTable slice H D (f r)).coeff k = 0)
    (hb : Agrees known B H)
    (hu : (systemMatrix known row expo
      (knownReduced (mapSlice ψ slice) (mapTests ψ f) e)).det ≠ 0) :
    runPath known row expo quot slice f e B = H := by
  obtain ⟨G, hn⟩ := factor_tests slice H D f e h
  have ht := transfer_bounds slice H D f e G hn
  have he := nonzero_system_det known row expo ψ slice f e hu
  rw [knownReduced_eq ht] at he
  exact reconstruct_line_with_solver slice H B known f e _ ht hb
    (pathSolve known row expo quot) (pathSolve_eq known row expo quot hquot _ he)

end Path

end WSlope

end

/-!
# Obtaining the reconstruction minor from the good-point condition

The coefficient index is a pair of test and monomial.  A square submatrix
on the omitted coordinates is selected from the separating family.  Each
selected monomial occurs in an explicit finite response polynomial.
-/

noncomputable section

namespace WSlope

open scoped Matrix

variable {P d : Nat} {σ K ι : Type} [Field K] [Fintype σ] [DecidableEq σ]
variable (known : σ → Prop) [DecidablePred known]

def coefficientTest (g : ι → Test σ K) (r : ι × (σ →₀ Nat))
    (v : Missing known → K) : K :=
  ∑ j : Missing known, entry g r.1 r.2 j * v j

theorem coefficientTest_sub (g : ι → Test σ K)
    (r : ι × (σ →₀ Nat)) (v w : Missing known → K) (c : K) :
    coefficientTest known g r (fun i => v i - w i * c) =
      coefficientTest known g r v - coefficientTest known g r w * c := by
  unfold coefficientTest
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]

theorem coefficientTest_eq (g : ι → Test σ K)
    (r : ι × (σ →₀ Nat)) (v : Missing known → K) :
    MvPolynomial.coeff r.2 (response g (fromMissing known v) r.1) =
      coefficientTest known g r v := by
  rw [response_coeff, ← Fintype.sum_subtype_add_sum_subtype known]
  have hz : (∑ x : {x // known x}, fromMissing known v x * entry g r.1 r.2 x) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [fromMissing, dif_pos x.property, zero_mul]
  rw [hz, zero_add]
  apply Finset.sum_congr rfl
  intro x _
  rw [fromMissing, dif_neg x.property]
  exact mul_comm _ _

theorem coefficientTest_detects (g : ι → Test σ K) (hg : Good known g)
    (v : Missing known → K)
    (hv : ∀ r, coefficientTest known g r v = 0) : ∀ j, v j = 0 := by
  have hs : Supported known (fromMissing known v) := by
    intro x hx
    exact dif_pos hx
  have he : ∀ a, tangent (g a) (fromMissing known v) = 0 := by
    intro a
    apply MvPolynomial.ext
    intro m
    rw [MvPolynomial.coeff_zero]
    exact (coefficientTest_eq known g (a,m) v).trans (hv _)
  intro j
  have h := hg _ hs he j
  rw [fromMissing, dif_neg j.property] at h
  exact h

/-- A good response admits a nonsingular square minor with one row per
missing column. -/
theorem exists_minor (g : ι → Test σ K) (hg : Good known g) :
    ∃ (row : Missing known → ι) (expo : Missing known → σ →₀ Nat),
      IsUnit (systemMatrix known row expo g).det := by
  obtain ⟨pick, hpick⟩ := select_rows (coefficientTest known g)
    (coefficientTest_sub known g) (coefficientTest_detects known g hg)
  let row := fun x => (pick x).1
  let expo := fun x => (pick x).2
  refine ⟨row, expo, ?_⟩
  let M := systemMatrix known row expo g
  apply (Matrix.isUnit_iff_isUnit_det M).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w hvw
  have hm : M *ᵥ (v-w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
  have hh : ∀ i, coefficientTest known g (pick i) (v-w) = 0 := fun i => congrFun hm i
  funext x
  exact sub_eq_zero.mp (hpick _ hh x)

/-- A selected coefficient row must be present in the finite support of
a response on some missing coordinate. -/
theorem minor_visible (g : ι → Test σ K)
    (row : Missing known → ι) (expo : Missing known → σ →₀ Nat)
    (hu : IsUnit (systemMatrix known row expo g).det) (r : Missing known) :
    ∃ j : Missing known,
      expo r ∈ (tangent (g (row r)) (unitVec K j.val)).support := by
  classical
  let M := systemMatrix known row expo g
  by_contra h
  have hz : ∀ j, M r j = 0 := by
    intro j
    by_contra hn
    apply h
    exact ⟨j, MvPolynomial.mem_support_iff.mpr hn⟩
  have he : (M * M⁻¹) r r = 1 := by rw [Matrix.mul_nonsing_inv M hu, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at he
  simp [hz] at he

end WSlope

end

/-!
# Complete single-line algorithm from observed finite data

Given the numerical center slice and the list of proper rows, first read the
normalization orders by finite search. Then search for a square response minor
on the omitted columns. The same minor works at every slope. A failed search
is represented by none. Under the raw hypotheses, failure cannot occur.
-/

noncomputable section

namespace WSlope

variable {P d : Nat} {σ ι K : Type}
variable [Field K] [DecidableEq K] [Fintype σ] [DecidableEq σ]
variable [Fintype ι] [DecidableEq ι] (known : σ → Prop) [DecidablePred known]

def eligible (g : ι → Test σ K) (pick : RowChoice known ι) : Bool :=
  decide ((systemMatrix known (rowIds known pick) (rowMonomials known pick) g).det ≠ 0)

def searchMinor (g : ι → Test σ K) : Option (RowChoice known ι) :=
  (candidates known g).find? (eligible known g)

theorem searchMinor_success (g : ι → Test σ K) (hg : Good known g) :
    ∃ pick, searchMinor known g = some pick ∧
      IsUnit (systemMatrix known (rowIds known pick) (rowMonomials known pick) g).det := by
  obtain ⟨row, expo, hu⟩ := exists_minor known g hg
  let pick : RowChoice known ι := fun r => (row r, expo r)
  have hp : pick ∈ candidates known g :=
    (candidates_iff known g pick).mpr (minor_visible known g row expo hu)
  have he : eligible known g pick = true := decide_eq_true hu.ne_zero
  obtain ⟨p, h, hp'⟩ := search_success known g (eligible known g) pick hp he
  exact ⟨p, h, isUnit_iff_ne_zero.mpr (of_decide_eq_true hp')⟩

end WSlope

end

/-!
# Reconstructing above a good specialization

All searches take place at a single numerical point. The operations along
the path use the same finite set of rows. The polynomial version computes
with a formal parameter r, specializes to the good center at r=0, and may
be evaluated at any parameter value after exact division.
-/

noncomputable section

namespace WSlope

open Polynomial

variable {P d : Nat} {σ ι K R : Type}
variable [Field K] [DecidableEq K] [Fintype σ] [DecidableEq σ]
variable [Fintype ι] [DecidableEq ι] (known : σ → Prop) [DecidablePred known]

section General

variable [CommRing R] (ψ : R →+* K) (quot : R → R → R)

def RawLower (slice : Slice P σ R) (H : Table P d (σ → R)) (D : σ → Tail R)
    (f : ι → Test σ R) (e : ι → Nat) : Prop :=
  ∀ r k, k < e r → (exactTable slice H D (f r)).coeff k = 0

def transportLine (slice : Slice P σ R) (f : ι → Test σ R)
    (peers : ι → List ι) (bound : Nat) (rows : PartialRows known P d R) :
    Option (Table P d (σ → R)) :=
  let e := readOrder (mapSlice ψ slice) (mapTests ψ f) peers bound
  let g := knownReduced (mapSlice ψ slice) (mapTests ψ f) e
  (searchMinor known g).map fun pick =>
    runPath known (rowIds known pick) (rowMonomials known pick) quot
      slice f e (pad known rows)

/-- The specialized reference need only have the same constant slice and
raw tests. The full line being reconstructed must obey its lower bounds. -/
theorem transportLine_eq (hquot : ∀ p q, q ≠ 0 → quot (q * p) q = p)
    {slice : Slice P σ R} {f : ι → Test σ R} {e : ι → Nat}
    {peers : ι → List ι} {bound : Nat}
    {H₀ : Table P d (σ → K)} {D₀ : σ → Tail K}
    (href : Guards (mapSlice ψ slice) H₀ D₀ (mapTests ψ f) e peers bound)
    (hg : Good known (exactReduced (mapSlice ψ slice) H₀ D₀ (mapTests ψ f) e))
    {H : Table P d (σ → R)} {D : σ → Tail R}
    (h : RawLower slice H D f e) :
    transportLine known ψ quot slice f peers bound (restrictRows known H) = some H := by
  obtain ⟨pick, hs, hu⟩ := searchMinor_success known _ (knownReduced_good href.lower hg)
  unfold transportLine
  simp only [readOrder_eq href, hs, Option.map_some]
  exact congrArg some (runPath_eq known _ _ quot hquot ψ slice f e _ H D h
    (pad_agrees known H) hu.ne_zero)

end General

/-- Complete line reconstruction along a path over K[r]. -/
def polynomialLine (slice : Slice P σ (Polynomial K)) (f : ι → Test σ (Polynomial K))
    (peers : ι → List ι) (bound : Nat) (rows : PartialRows known P d (Polynomial K)) :
    Option (Table P d (σ → Polynomial K)) :=
  transportLine known constantCoeff exactQuot slice f peers bound rows

theorem polynomialLine_eq {slice : Slice P σ (Polynomial K)}
    {f : ι → Test σ (Polynomial K)} {e : ι → Nat}
    {peers : ι → List ι} {bound : Nat}
    {H₀ : Table P d (σ → K)} {D₀ : σ → Tail K}
    (href : Guards (mapSlice constantCoeff slice) H₀ D₀ (mapTests constantCoeff f)
      e peers bound)
    (hg : Good known (exactReduced (mapSlice constantCoeff slice) H₀ D₀
      (mapTests constantCoeff f) e))
    {H : Table P d (σ → Polynomial K)} {D : σ → Tail (Polynomial K)}
    (h : RawLower slice H D f e) :
    polynomialLine known slice f peers bound (restrictRows known H) = some H :=
  transportLine_eq (P := P) (d := d) (σ := σ) (ι := ι) (R := Polynomial K) (K := K)
    known constantCoeff exactQuot exactQuot_mul (slice := slice) (f := f) (e := e)
    (peers := peers) (bound := bound) (H₀ := H₀) (D₀ := D₀) href hg (H := H) (D := D) h

end WSlope

end

/-!
# Evaluation of a reconstructed coordinate line

The recovered table represents all positive external degrees. Adding its
constant slice evaluates the new coefficient slice. For a path through
the good point, the displacement r(b-c) specializes to zero at the initial
point and to b-c at the endpoint. The endpoint may have singular tests.
-/

noncomputable section

namespace WSlope

open Polynomial

variable {P d : Nat} {σ K L : Type}

section Evaluation

variable [CommRing K] [CommRing L]

def mapTable (ψ : K →+* L) (H : Table P d (σ → K)) : Table P d (σ → L) :=
  fun i x => ψ (H i x)

def evalLine (slice : Slice P σ K) (H : Table P d (σ → K)) (z : K) :
    Slice P σ K :=
  fun b x => slice b x + ∑ a : Fin d, H (b,a) x * z ^ (a.val+1)

def displacement (b c : K) : Polynomial K := X * C (b-c)

end Evaluation

section Step

end Step

end WSlope

end
