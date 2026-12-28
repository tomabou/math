import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import WeightedEdmonds.Scaling.Pencils

section
/-
Main determinant statement in standard mathlib notation. Only the original
coefficient matrices A i have bounded rank. No assumption is imposed on A₀.

The reference transformation uses the full support. The modules under Tables
implement its queries by sparse interpolation and reconstruction.
-/

namespace WScaling.Polynomial
open MvPolynomial
variable {n d N a b : ℕ} {K : Type} [Field K]

theorem width_eq_rank (M : Matrix (Fin a) (Fin b) K) : width M = M.rank :=
  M.rank_eq_finrank_span_cols.symm

/-- The rank restriction gives the actual degree bound for every coordinate. -/
theorem degree_le_rank (A₀ : Square N K) (A : Fin n → Square N K) (i : Fin n) :
    degreeOf i (pencil A₀ A).det ≤ (A i).rank := by
  rw [← width_eq_rank]
  exact pencil_width _ _ _

theorem auxiliary_degree (A₀ : Square N K) (A : Fin n → Square N K)
    (h : ∀ i, (A i).rank ≤ d) (j : Fin (n+N*N)) :
    degreeOf j (pencil A₀ (augment A)).det ≤ max 1 d :=
  augmented_degree A₀ A (fun i => (width_eq_rank _).le.trans (h i)) j

end WScaling.Polynomial

end

section
/-
Finite-grid choices for the initial point. A nonzero determinant
requirement is simultaneous with all prescribed polynomial tests.
-/

namespace WScaling.Polynomial
open MvPolynomial
open scoped NNRat
variable {I : Type} {K : Type} [Field K] {n m N : ℕ}

theorem hit (F : Poly n K) (hn : F ≠ 0) (grid : Finset K)
    (hg : F.totalDegree < grid.card) :
    ∃ x : Fin n → K, (∀ i, x i ∈ grid) ∧ eval x F ≠ 0 := by
  classical
  by_contra h
  have hall : ∀ x : Fin n → K, (∀ i, x i ∈ grid) → eval x F = 0 := by
    intro x hx
    by_contra he
    exact h ⟨x, hx, he⟩
  have hh := schwartz_zippel_totalDegree hn grid
  have hv : (grid.card : ℚ≥0) > 0 := Nat.cast_pos.mpr (by omega)
  have hv' : (F.totalDegree : ℚ≥0) < grid.card := Nat.cast_lt.mpr hg
  rw [Finset.filter_eq_self.mpr (fun x hx => hall x (Fintype.mem_piFinset.mp hx)),
    Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_pow, div_self (pow_ne_zero _ hv.ne')] at hh
  exact (not_lt_of_ge hh) ((div_lt_one₀ hv).mpr hv')

theorem hit_with [Fintype I] (F : I → Poly n K) (G : Poly n K)
    (hf : ∀ i, F i ≠ 0) (hg : G ≠ 0) (grid : Finset K)
    (hsize : G.totalDegree + ∑ i, (F i).totalDegree < grid.card) :
    ∃ x : Fin n → K, (∀ i, x i ∈ grid) ∧ eval x G ≠ 0 ∧ ∀ i, eval x (F i) ≠ 0 := by
  have hp : ∏ i, F i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (by intro i _; exact hf i)
  have hd : (G * ∏ i, F i).totalDegree < grid.card := by
    apply lt_of_le_of_lt _ hsize
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left (totalDegree_finset_prod _ _) _)
  obtain ⟨x, hx, hn⟩ := hit _ (mul_ne_zero hg hp) grid hd
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hn
  exact ⟨x, hx, hn.1, fun i => hn.2 i (Finset.mem_univ i)⟩

theorem eval_substitution (f : Poly n K) (g : Fin n → Poly m K) (x : Fin m → K) :
    eval x (eval₂Hom C g f) = eval (fun i => eval x (g i)) f := by
  have h : (eval x).comp (eval₂Hom C g) = eval (fun i => eval x (g i)) := by
    apply ringHom_ext
    · intro r
      simp
    · intro i
      simp
  exact DFunLike.congr_fun h f

theorem affine_degree (f : Poly n K) (g : Fin n → Poly m K)
    (hg : ∀ i, (g i).totalDegree ≤ 1) :
    (eval₂Hom C g f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro a ha
  rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp)]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, Nat.zero_add]
  apply (totalDegree_finset_prod _ _).trans
  have he := le_totalDegree ha
  rw [Finsupp.sum_fintype _ _ (by simp)] at he
  apply le_trans _ he
  apply Finset.sum_le_sum
  intro i _
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (hg i)).trans (Nat.mul_one _).le)

end WScaling.Polynomial

end

/-
Eliminating whole weight layers. T_z rescales variable i by z^(w i).
The algebra is valid for signed weights in arbitrary characteristic.
-/

noncomputable section
namespace WScaling.Layers
open MvPolynomial WScaling.Polynomial
variable {K : Type} [Field K] {n d : ℕ}

def phase (z : Kˣ) (a : ℤ) : K := ↑(z^a)

theorem phase_add (z : Kˣ) (a b : ℤ) : phase z (a+b) = phase z a * phase z b := by
  rw [phase,zpow_add,Units.val_mul]; rfl

theorem phase_sum {I : Type} (z : Kˣ) (s : Finset I) (f : I → ℤ) :
    phase z (∑ i ∈ s, f i) = ∏ i ∈ s, phase z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, phase_add, ih]

theorem phase_pow (z : Kˣ) (a : ℤ) (j : ℕ) :
    phase z (a * j) = phase z a ^ j := by
  rw [phase,zpow_mul,zpow_natCast,Units.val_pow_eq_pow_val]
  rfl

def twist (w : Weight n) (z : Kˣ) : Poly n K →+* Poly n K :=
  eval₂Hom C (fun i => C (phase z (w i)) * X i)

theorem twist_monomial (w : Weight n) (z : Kˣ) (a : Mon n) (c : K) :
    twist w z (monomial a c) = C (phase z (dot w a)) * monomial a c := by
  rw [twist,eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp),
    monomial_eq,Finsupp.prod_fintype _ _ (by simp),dot_sum,phase_sum]
  simp only [phase_pow,mul_pow,Finset.prod_mul_distrib,← map_pow,← map_prod]
  rw [mul_left_comm]

theorem twist_coeff (w : Weight n) (z : Kˣ) (P : Poly n K) (a : Mon n) :
    coeff a (twist w z P) = phase z (dot w a) * coeff a P := by
  conv_lhs => rw [P.as_sum,map_sum,coeff_sum]
  rw [Finset.sum_eq_single a]
  · rw [twist_monomial,coeff_C_mul,coeff_monomial,if_pos rfl]
  · intro b _ hb
    rw [twist_monomial,coeff_C_mul,coeff_monomial,if_neg hb,mul_zero]
  · intro ha
    simp [notMem_support_iff.mp ha]

end WScaling.Layers

end

/-
Finite-sample interface and interpolation. The invertibility proof works
over any field containing d+1 distinct nodes. The implementation uses
the inverse of an explicit square matrix.
-/

noncomputable section
namespace WScaling.Interface
open MvPolynomial WScaling.Polynomial
variable {n d p : ℕ} {K : Type} [Field K]

abbrev Samples (n p : ℕ) (K : Type) := (Fin n → K) → Fin p → K
abbrev Family (n p : ℕ) (K : Type) [Field K] := Fin p → Poly n K

def Evaluates (F : Family n p K) (Q : Samples n p K) : Prop :=
  ∀ x b, Q x b = MvPolynomial.eval x (F b)

def PerDegree (d : ℕ) (F : Family n p K) : Prop :=
  ∀ b i, degreeOf i (F b) ≤ d

abbrev Nodes (d : ℕ) (K : Type) := Fin (d+1) ↪ K

def powers (z : Nodes d K) : Square (d+1) K :=
  Matrix.of fun i j => z i ^ (j:ℕ)

def uni (x : Fin (d+1) → K) : Poly 1 K :=
  ∑ i, C (x i) * X 0 ^ (i:ℕ)

theorem uni_degree (x : Fin (d+1) → K) : (uni x).totalDegree ≤ d := by
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_pow _ _).trans
  rw [totalDegree_X, Nat.mul_one]
  omega

theorem uni_coeff (x : Fin (d+1) → K) (i : Fin (d+1)) :
    coeff (Finsupp.single 0 (i:ℕ)) (uni x) = x i := by
  rw [uni, coeff_sum, Fintype.sum_eq_single i]
  · simp [coeff_C_mul, coeff_single_X_pow]
  · intro j hij
    have hne : (j:ℕ) ≠ i := Fin.val_ne_of_ne hij
    have hg : ¬ ((j:ℕ) = 0 ∧ (i:ℕ) = 0) := by omega
    simp only [coeff_C_mul, coeff_single_X_pow, true_and, hne, hg, false_or, if_false, mul_zero]

theorem powers_apply (z : Nodes d K) (x : Fin (d+1) → K) (i : Fin (d+1)) :
    (powers z).mulVecLin x i = eval (fun _ : Fin 1 => z i) (uni x) := by
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, uni, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [powers, mul_comm]

theorem powers_unit (z : Nodes d K) : IsUnit (powers z).det := by
  classical
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective (powers z).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have hu : uni x = 0 := by
    by_contra hn
    have hcard : (Finset.univ.image z).card = d+1 := by
      rw [Finset.card_image_of_injective _ z.injective, Finset.card_univ, Fintype.card_fin]
    obtain ⟨y, hy, he⟩ := hit _ hn (Finset.univ.image z) (by rw [hcard]; exact Nat.lt_succ_of_le (uni_degree x))
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hy 0)
    have hym : y = (fun _ => z i) := by
      funext j
      rw [Subsingleton.elim j (0 : Fin 1)]
      exact hi.symm
    rw [hym, ← powers_apply, hx] at he
    exact he rfl
  funext i
  rw [← uni_coeff x i, hu, coeff_zero]
  rfl

theorem recover_power (z : Nodes d K) (k : Fin (d+1)) {a : ℕ} (ha : a ≤ d) :
    ∑ j, (powers z)⁻¹ k j * z j ^ a = if (k:ℕ) = a then 1 else 0 := by
  let i : Fin (d+1) := ⟨a, by omega⟩
  have he := congrArg (fun M : Square (d+1) K => M k i)
    (Matrix.nonsing_inv_mul _ (powers_unit z))
  change ((powers z)⁻¹ * powers z) k i = (1 : Square (d+1) K) k i at he
  rw [Matrix.mul_apply, Matrix.one_apply] at he
  simpa [powers, Fin.ext_iff, i] using he

end WScaling.Interface

end

section
/-
Response polynomials f_i(V_i R U_i) for a matrix R affine-linear in
independent parameters. Transfer all open tests to a common finite grid.
-/

namespace WScaling.Polynomial
open MvPolynomial
variable {I : Type} {K : Type} [Field K] {a b c N m : ℕ}

abbrev Rect (a b : ℕ) (K : Type) := Matrix (Fin a) (Fin b) K

def pack {A : Type} (M : Rect a b A) : Fin (a*b) → A :=
  fun i =>
    let e : Fin a × Fin b := finProdFinEquiv.symm i
    M e.1 e.2

def unpack {A : Type} (x : Fin (a*b) → A) : Rect a b A :=
  Matrix.of fun i j => x (finProdFinEquiv (i,j))

theorem unpack_pack {A : Type} (M : Rect a b A) : unpack (pack M) = M := by
  apply Matrix.ext
  intro i j
  have h := (finProdFinEquiv (m := a) (n := b)).symm_apply_apply (i,j)
  exact congrArg (fun p : Fin a × Fin b => M p.1 p.2) h

noncomputable def genericMatrix (a b : ℕ) (K : Type) [Field K] :
    Rect a b (Poly (a*b) K) := unpack X

theorem variables_eval (x : Fin (a*b) → K) :
    (genericMatrix a b K).map (eval x) = unpack x := by
  apply Matrix.ext
  intro i j
  simp [genericMatrix, unpack]

def DegreeOne (M : Rect a b (Poly m K)) : Prop :=
  ∀ i j, (M i j).totalDegree ≤ 1

theorem variables_degree : DegreeOne (genericMatrix a b K) := by
  intro i j
  simp [genericMatrix,unpack]

theorem DegreeOne.left {M : Rect a b (Poly m K)} (h : DegreeOne M) (L : Rect c a K) :
    DegreeOne (L.map (C : K →+* Poly m K) * M) := by
  intro i j
  rw [Matrix.mul_apply]
  apply totalDegree_finsetSum_le
  intro k _
  apply (totalDegree_mul _ _).trans
  rw [Matrix.map_apply, totalDegree_C, Nat.zero_add]
  exact h k j

theorem DegreeOne.right {M : Rect a b (Poly m K)} (h : DegreeOne M) (L : Rect b c K) :
    DegreeOne (M * L.map (C : K →+* Poly m K)) := by
  intro i j
  rw [Matrix.mul_apply]
  apply totalDegree_finsetSum_le
  intro k _
  apply (totalDegree_mul _ _).trans
  rw [Matrix.map_apply, totalDegree_C, Nat.add_zero]
  exact h i k

theorem DegreeOne.det {M : Square N (Poly m K)} (h : DegreeOne M) :
    M.det.totalDegree ≤ N := by
  have he : (∑ _ : Fin N, (1 : ℕ)) = N := by simp
  exact (det_column_total M (fun _ => 1) h).trans he.le

theorem eval_const_mat (L : Rect a b K) (x : Fin m → K) :
    (L.map (C : K →+* Poly m K)).map (eval x) = L := by
  apply Matrix.ext
  intro i j
  simp

noncomputable def response (R : Square N (Poly m K)) (V : Rect a N K) (U : Rect N b K)
    (f : Poly (a*b) K) : Poly m K :=
  eval₂Hom C (pack (V.map (C : K →+* Poly m K) * R * U.map (C : K →+* Poly m K))) f

theorem response_degree (R : Square N (Poly m K)) (h : DegreeOne R)
    (V : Rect a N K) (U : Rect N b K) (f : Poly (a*b) K) :
    (response R V U f).totalDegree ≤ f.totalDegree := by
  apply affine_degree
  intro i
  exact ((h.left V).right U) _ _

theorem response_eval (R : Square N (Poly m K)) (V : Rect a N K) (U : Rect N b K)
    (f : Poly (a*b) K) (x : Fin m → K) :
    eval x (response R V U f) = eval (pack (V * R.map (eval x) * U)) f := by
  rw [response, eval_substitution]
  apply congrArg (fun y => eval y f)
  have h : ∀ M : Rect a b (Poly m K), (fun i => eval x (pack M i)) = pack (M.map (eval x)) :=
    fun _ => rfl
  rw [h, Matrix.map_mul, Matrix.map_mul, eval_const_mat, eval_const_mat]

end WScaling.Polynomial

end

/-
The composed filter is a sum of j+1 ordinary determinants after j
layers. Every scaled coefficient matrix still satisfies the rank bound.
-/

noncomputable section
namespace WScaling.Layers
open MvPolynomial WScaling.Polynomial
variable {K : Type} [Field K] {n d N : ℕ}

def oscillate (w : Weight n) (z : Kˣ) (A : Fin n → Square N K) (i : Fin n) :
    Square N K := phase z (w i) • A i

theorem oscillate_rank (w : Weight n) (z : Kˣ) (A : Fin n → Square N K) (i : Fin n)
    (h : (A i).rank ≤ d) : (oscillate w z A i).rank ≤ d := by
  have he := Matrix.rank_mul_le_right (phase z (w i) • (1 : Square N K)) (A i)
  rw [Matrix.smul_mul,Matrix.one_mul] at he
  exact he.trans h

theorem twist_det (w : Weight n) (z : Kˣ) (A₀ : Square N K) (A : Fin n → Square N K) :
    twist w z (pencil A₀ A).det = (pencil A₀ (oscillate w z A)).det := by
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  change twist w z (entry (A₀ i j) (fun k => A k i j)) =
    entry (A₀ i j) (fun k => oscillate w z A k i j)
  simp only [entry,twist,map_add,eval₂Hom_C,map_sum,map_mul,eval₂Hom_X',
    oscillate, Matrix.smul_apply,smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm (C _),mul_assoc]

end WScaling.Layers

end

/-
An individual-degree slice is available from d+1 evaluations on a line.
Multiplying one coordinate of the target by each node also works when the
target coordinate is zero. No division by that coordinate occurs.
-/

noncomputable section
namespace WScaling.Interface
open MvPolynomial WScaling.Polynomial
variable {n d : ℕ} {K : Type} [Field K]

def scaleAt (x : Fin n → K) (i : Fin n) (y : K) : Fin n → K :=
  fun j => (if i = j then y else 1) * x j

def scalePoly (i : Fin n) (y : K) : Poly n K →+* Poly n K :=
  eval₂Hom C (fun j => C (if i = j then y else 1) * X j)

theorem scale_eval (x : Fin n → K) (i : Fin n) (y : K) (F : Poly n K) :
    eval x (scalePoly i y F) = eval (scaleAt x i y) F := by
  rw [scalePoly, eval_substitution]
  apply congrArg (fun r => eval r F)
  funext j
  simp [scaleAt]

theorem scale_monomial (i : Fin n) (y : K) (a : Mon n) (c : K) :
    scalePoly i y (monomial a c) = C (y ^ a i) * monomial a c := by
  rw [scalePoly, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp),
    monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
  have he : ∏ j, (if i = j then y else 1) ^ a j = y ^ a i := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  rw [he, mul_left_comm]

theorem scale_coeff (i : Fin n) (y : K) (F : Poly n K) (a : Mon n) :
    coeff a (scalePoly i y F) = y ^ a i * coeff a F := by
  conv_lhs => rw [F.as_sum, map_sum, coeff_sum]
  rw [Finset.sum_eq_single a]
  · rw [scale_monomial, coeff_C_mul, coeff_monomial, if_pos rfl]
  · intro b _ hb
    rw [scale_monomial, coeff_C_mul, coeff_monomial, if_neg hb, mul_zero]
  · intro ha
    simp [notMem_support_iff.mp ha]

def mask (z : Nodes d K) (i : Fin n) (k : Fin (d+1)) (F : Poly n K) : Poly n K :=
  ∑ j, C ((powers z)⁻¹ k j) * scalePoly i (z j) F

def sampleMask (z : Nodes d K) (i : Fin n) (k : Fin (d+1))
    (Q : (Fin n → K) → K) (x : Fin n → K) : K :=
  ∑ j, (powers z)⁻¹ k j * Q (scaleAt x i (z j))

theorem mask_eval (z : Nodes d K) (i : Fin n) (k : Fin (d+1)) (F : Poly n K)
    (x : Fin n → K) :
    eval x (mask z i k F) = sampleMask z i k (fun y => eval y F) x := by
  simp [mask, sampleMask, scale_eval]

theorem mask_coeff (z : Nodes d K) (i : Fin n) (k : Fin (d+1)) (F : Poly n K)
    (a : Mon n) (h : degreeOf i F ≤ d) :
    coeff a (mask z i k F) = if (k:ℕ) = a i then coeff a F else 0 := by
  rw [mask, coeff_sum]
  simp only [coeff_C_mul, scale_coeff, ← mul_assoc, ← Finset.sum_mul]
  by_cases ha : a ∈ F.support
  · rw [recover_power z k ((monomial_le_degreeOf i ha).trans h)]
    split <;> simp
  · simp [notMem_support_iff.mp ha]

theorem mask_degree (z : Nodes d K) (i : Fin n) (k : Fin (d+1)) (F : Poly n K)
    (j : Fin n) (h : degreeOf i F ≤ d) : degreeOf j (mask z i k F) ≤ degreeOf j F := by
  apply degreeOf_le_iff.mpr
  intro a ha
  have hh := mem_support_iff.mp ha
  rw [mask_coeff z i k F a h] at hh
  split at hh
  · exact monomial_le_degreeOf j (mem_support_iff.mpr hh)
  · contradiction

end WScaling.Interface

end

section
/-
Two constructions of simultaneous numerical centers. The input is a
family of polynomial open tests on the local response maps H ↦ V_i H U_i.
The hypotheses ask only that each test individually admit a witness.
-/

namespace WScaling.Polynomial
open MvPolynomial
variable {I : Type} {K : Type} [Field K] {a b r N m : ℕ}

theorem eval_det (M : Square N (Poly m K)) (x : Fin m → K) :
    eval x M.det = (M.map (eval x)).det := RingHom.map_det (eval x) M

end WScaling.Polynomial

end
