import BDResp
import BDMatrixProfile

/-!
# Integer coefficient matrices and regular evaluations

For each shape the union of polynomial supports supplies one finite
column set used over every field. The zero and nonzero criteria are
proved with linear functionals, without choosing bases of the spans.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank
open MvPolynomial

variable {d h n : ℕ} {F : Type} [Field F]

abbrev Covec (d h n : ℕ) (F : Type) [Field F] := Vec d h n F →ₗ[F] F

def universal (d h n : ℕ) : Vec d h n (MvPolynomial (Fin n) (Poly d n)) :=
  cleared h (fun a => C (X a)) X

def exponents (d h n : ℕ) : Finset (Fin n →₀ ℕ) :=
  Finset.univ.biUnion fun p => (universal d h n p).support

abbrev Columns (d h n : ℕ) := ↥(exponents d h n)

def coefficients (d : ℕ) : CoeffFamily d (Columns d) :=
  fun h n => Matrix.of fun p j => coeff j.1 (universal d h n p)

def observations (d : ℕ) : Profile d := matrixProfile (coefficients d)

lemma linear_value {ι : Type} [Fintype ι] [DecidableEq ι] (L : (ι → F) →ₗ[F] F)
    (v : ι → F) : L v = ∑ i, L (Pi.single i 1) * v i := by
  have H : (∑ i, v i • (Pi.single i (1 : F) : ι → F)) = v := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv => lhs; rw [← H]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, mul_comm]

def witnessPoly (D : Data d n F) (L : Covec d h n F) : MvPolynomial (Fin n) F := by
  classical
  exact ∑ p, C (L (Pi.single p 1)) *
    MvPolynomial.map (onData D) (universal d h n p)

lemma eval_universal (D : Data d n F) (x : Point n F) (p : OI.Slots d h n) :
    eval x (MvPolynomial.map (onData D) (universal d h n p)) = cleared h D x p := by
  unfold universal
  rw [map_cleared, map_cleared]
  simp only [Function.comp_def, map_X, map_C, onData_X, eval_C, eval_X]

lemma eval_witness (D : Data d n F) (L : Covec d h n F) (x : Point n F) :
    eval x (witnessPoly D L) = L (cleared h D x) := by
  classical
  rw [linear_value]
  simp only [witnessPoly, map_sum, map_mul, eval_C, eval_universal]

lemma coeff_witness (D : Data d n F) (L : Covec d h n F) (m : Fin n →₀ ℕ) :
    coeff m (witnessPoly D L) = L (fun p => onData D (coeff m (universal d h n p))) := by
  classical
  rw [linear_value]
  simp only [witnessPoly, coeff_sum, coeff_C_mul, coeff_map]

lemma hit_witness {D : Data d n F} {L : Covec d h n F} {x : Point n F} :
    eval x (witnessPoly D L) ≠ 0 ↔ Reg D x ∧ L (tensor h (resp D x)) ≠ 0 := by
  rw [eval_witness]
  by_cases ok : Reg D x
  · rw [ok.cleared_eq, map_smul, smul_eq_mul]
    have a : (gate D x).det ^ (h+1) ≠ 0 := pow_ne_zero _ ok
    simp [a, ok]
  · simp [cleared_irreg ok, ok]

lemma column_iff [Infinite F] (D : Data d n F) (L : Covec d h n F) :
    (∃ a : Columns d h n, L (fun p => onData D (coefficients d h n p a)) ≠ 0) ↔
      ∃ x, Reg D x ∧ L (tensor h (resp D x)) ≠ 0 := by
  constructor
  · rintro ⟨a,ha⟩
    by_contra! bad
    have hz : witnessPoly D L = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_zero]
      exact by_contra fun hx => (hit_witness.mp hx).2 (bad x (hit_witness.mp hx).1)
    exact ha (by simpa only [coeff_witness, coeff_zero] using congrArg (coeff a.1) hz)
  · rintro ⟨x,hx,ne⟩
    by_contra! bad
    apply (hit_witness.mpr ⟨hx,ne⟩)
    suffices witnessPoly D L = 0 by rw [this,map_zero]
    apply MvPolynomial.ext
    intro m
    rw [coeff_witness, coeff_zero]
    by_cases mem : m ∈ exponents d h n
    · exact bad ⟨m,mem⟩
    have hz : ∀ p, coeff m (universal d h n p) = 0 := by
      intro p
      by_contra H
      exact mem (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, mem_support_iff.mpr H⟩)
    simp only [hz, map_zero, ← Pi.zero_def]

theorem proper_hit [Infinite F] {D : Data d n F} (done : Done (observations d) h D)
    (L : Covec d h n F) {x : Point n F} (ok : Reg D x)
    (hit : L (tensor h (resp D x)) ≠ 0) :
    ∃ k, k < n ∧ ∃ (f : Inc k n) (y : Point k F), Reg (pull D f) y ∧
      L (padding f (tensor h (resp (pull D f) y))) ≠ 0 := by
  obtain ⟨a,ha⟩ := (column_iff D L).mpr ⟨x,ok,hit⟩
  obtain ⟨k,lt,f,j,hj⟩ := matrixEscape (coefficients d) D done L a ha
  exact ⟨k,lt,f,(column_iff (pull D f) (L.comp (padding f))).mp ⟨j,hj⟩⟩

end BoundedRank
