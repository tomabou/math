import Rank2.Synth.Language
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! A univariate polynomial whose coefficients are terms in the
variables yet to be eliminated. The size is a strict degree bound, so
zero size is permitted. Semantic polynomials are used in proofs only. -/
set_option autoImplicit false
namespace Rank2.Synth.Eliminate
open Polynomial

structure U where
  size : ℕ
  term : ℕ → Tm

namespace U

def atD (p : U) (i : ℕ) : Tm := if i < p.size then p.term i else .zero

variable {K : Type} [Field K] {x : ℕ → K} {p q : U} {i d : ℕ}

noncomputable def poly (x : ℕ → K) (p : U) : K[X] :=
  ∑ i ∈ Finset.range p.size, monomial i ((p.term i).eval x)

theorem coeff (p : U) (x : ℕ → K) (i : ℕ) :
    (p.poly x).coeff i = (p.atD i).eval x := by
  simp only [poly,finsetSum_coeff,coeff_monomial,Finset.sum_ite_eq',Finset.mem_range]
  unfold atD
  split <;> rfl

theorem gone (h : p.size ≤ i) : (p.poly x).coeff i = 0 := by
  rw [coeff,atD,ite_eq_right (by omega)]
  rfl

theorem short (hp : p.poly x ≠ 0) : (p.poly x).natDegree < p.size := by
  by_contra! he
  exact (leadingCoeff_ne_zero.mpr hp) ((coeff_natDegree).symm.trans (gone he))

/-- Package the coefficients of an already bounded polynomial. -/
theorem pack {d : ℕ} {f : ℕ → Tm} {r : K[X]}
    (he : ∀ i, (f i).eval x = r.coeff i)
    (hz : ∀ i, d ≤ i → r.coeff i = 0) : (U.mk d f).poly x = r := by
  apply Polynomial.ext
  intro i
  simp only [coeff,atD]
  split
  · exact he i
  · exact (hz i (by omega)).symm

def const (t : Tm) : U := ⟨1,fun _ => t⟩
def var : U := ⟨2,fun i => if i = 0 then .zero else .one⟩

@[simp] theorem poly_const (x : ℕ → K) (t : Tm) :
    (const t).poly x = C (t.eval x) := by
  simp [poly,const]

@[simp] theorem poly_var (x : ℕ → K) : var.poly x = X := by
  apply Polynomial.ext
  intro i
  simp only [coeff,var,atD,coeff_X]
  split_ifs <;> first | rfl | omega

end U
end Rank2.Synth.Eliminate
