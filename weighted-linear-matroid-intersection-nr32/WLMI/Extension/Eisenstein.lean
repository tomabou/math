import WLMI.Extension.Seal
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.AdjoinRoot

/-!
# Every rational ticket defines a number field

This argument is independent of the sampling event. Even a rejected
trial uses a genuine power basis, with small integral structure data.
-/
noncomputable section
namespace WLMI.Uniform.Equation
open Polynomial
variable {d : ℕ}

def low (c : Fin d → ℕ) : ℤ[X] :=
  ∑ i, C (4*(c i : ℤ)+2) * X ^ i.val

def integral (c : Fin d → ℕ) : ℤ[X] := X^d - low c

def rational (c : Fin d → ℕ) : ℚ[X] :=
  (integral c).map (Int.castRingHom ℚ)

theorem low_degree (c : Fin d → ℕ) : (low c).degree < d := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [low, finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ => by
    rw [coeff_C_mul_X_pow, ite_eq_right (show m ≠ i.val by omega)]

theorem monic (c : Fin d → ℕ) : (integral c).Monic :=
  monic_X_pow_sub (low_degree c)

theorem degree_integral (c : Fin d → ℕ) : (integral c).degree = d := by
  rw [integral, degree_sub_eq_left_of_degree_lt, degree_X_pow]
  rw [degree_X_pow]
  exact low_degree c

theorem coeff_low (c : Fin d → ℕ) (i : Fin d) :
    (integral c).coeff i = -(4*(c i : ℤ)+2) := by
  rw [integral, coeff_sub, coeff_X_pow, ite_eq_right i.isLt.ne, zero_sub, low, finsetSum_coeff]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp only [coeff_C_mul_X_pow, ite_true]
  · intro j _ hj
    rw [coeff_C_mul_X_pow, ite_eq_right (mt Fin.ext hj.symm)]
  · simp

theorem irreducible_integral (c : Fin d → ℕ) (hd : 0 < d) :
    Irreducible (integral c) := by
  have hp : (Ideal.span ({2} : Set ℤ)).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  apply irreducible_of_eisenstein_criterion hp _ _ _ _ (monic c).isPrimitive
  · rw [(monic c).leadingCoeff, Ideal.mem_span_singleton]
    norm_num
  · intro m hm
    rw [degree_integral, Nat.cast_lt] at hm
    rw [Ideal.mem_span_singleton, coeff_low c ⟨m,hm⟩]
    refine ⟨-(2 * (c ⟨m,hm⟩ : ℤ) + 1), by ring⟩
  · rw [degree_integral]
    exact_mod_cast hd
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_low c ⟨0,hd⟩]
    norm_num
    omega

theorem irreducible (c : Fin d → ℕ) (hd : 0 < d) : Irreducible (rational c) :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (monic c).isPrimitive).mp
    (irreducible_integral c hd)

theorem degree_rational (c : Fin d → ℕ) : (rational c).natDegree = d := by
  rw [rational, (monic c).natDegree_map]
  exact natDegree_eq_of_degree_eq_some (degree_integral c)

theorem relation (c : Fin d → ℕ) :
    rational c = X^d - ∑ i, C (adjust (c i : ℚ)) * X ^ i.val := by
  simp [rational, integral, low, Polynomial.map_sum, adjust, map_ofNat]

theorem adjusted_bound (x : ℕ) (hx : x < 2^(3*d)) :
    |4*(x : ℤ)+2| ≤ (2 : ℤ)^(3*d+2) := by
  rw [abs_of_nonneg (by positivity), pow_add]
  have : (x : ℤ) < (2 : ℤ)^(3*d) := by exact_mod_cast hx
  norm_num
  omega

theorem has_basis (c : Fin d → ℕ) (hd : 0 < d) :
    ∃ b : Module.Basis (Fin d) ℚ (AdjoinRoot (rational c)),
      (∀ i, b i = AdjoinRoot.root (rational c) ^ i.val) ∧
      AdjoinRoot.root (rational c) ^ d = ∑ i, adjust (c i : ℚ) • b i := by
  let f := rational c
  have hf : f ≠ 0 := (irreducible c hd).ne_zero
  let p := AdjoinRoot.powerBasis hf
  have h : p.dim = d := (AdjoinRoot.powerBasis_dim hf).trans (degree_rational c)
  let b := p.basis.reindex (finCongr h)
  have hb (i : Fin d) : b i = AdjoinRoot.root f ^ i.val := by
    rw [show b = _ from rfl, Module.Basis.reindex_apply, p.basis_eq_pow]
    rfl
  refine ⟨b,hb,?_⟩
  have hr : AdjoinRoot.mk f (X^d - ∑ i, C (adjust (c i : ℚ)) * X ^ i.val) = 0 := by
    rw [← relation]
    exact AdjoinRoot.mk_self
  rw [map_sub, sub_eq_zero, map_pow, AdjoinRoot.mk_X, map_sum] at hr
  rw [hr]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_mul, AdjoinRoot.mk_C, map_pow, AdjoinRoot.mk_X, hb, Algebra.smul_def]
  rfl

end WLMI.Uniform.Equation
