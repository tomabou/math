import Rank2.BudgetInt.Round
import Rank2.Assembly.Budget

/-! A finite tuple of natural numbers determines the budget and the
height limit at each shape. No real, polynomial or existence proof is
needed to run the two definitions. -/
set_option autoImplicit false
namespace Rank2.Synth

variable {n p m r s : ℕ}

open Polynomial Assembly

structure Config where
  scale : ℕ
  numerator : ℕ
  denominator : ℕ
  coefficient : ℕ
  degree : ℕ
  deriving Repr, DecidableEq

namespace Config

def term (A : Config) (x i j : ℕ) : ℕ :=
  rounded x (i*A.denominator+j*A.numerator) (j*A.denominator)

def work (A : Config) (n p m : ℕ) (full : Bool) : ℕ :=
  A.scale * (A.term (extent n p m) 9 4 +
    if full then A.term (width m) 7 2 else A.term (width m) 599 200)

def limit (A : Config) (n p m : ℕ) : ℕ :=
  A.coefficient * extent n p m ^ A.degree

end Config

namespace BudgetInt

theorem denominator {ε : ℝ} (hε : 0 < ε) :
    ∃ r s : ℕ, 0 < s ∧ ε/2 ≤ (r:ℝ)/s ∧ (r:ℝ)/s ≤ ε := by
  obtain ⟨s,hs⟩ := exists_nat_gt (2/ε)
  have hs' : (0:ℝ) < s := lt_trans (by positivity) hs
  have he := (div_lt_iff₀ hε).mp hs
  refine ⟨⌈ε/2*s⌉₊,s,by exact_mod_cast hs',(le_div_iff₀ hs').mpr
    (Nat.le_ceil _),(div_le_iff₀ hs').mpr ?_⟩
  linarith only [he,Nat.ceil_lt_add_one (show 0 ≤ ε/2*s by positivity)]

theorem polynomial (R : ℕ[X]) :
    ∃ c d : ℕ, ∀ x : ℕ, 1 ≤ x → R.eval x ≤ c*x^d := by
  induction R using Polynomial.induction_on' with
  | monomial n a =>
    exact ⟨a,n,fun x _ => by simp⟩
  | add R S hr hs =>
    obtain ⟨c,d,hc⟩ := hr
    obtain ⟨e,f,he⟩ := hs
    refine ⟨c+e,d+f,fun x hx => ?_⟩
    rw [Polynomial.eval_add,add_mul]
    exact Nat.add_le_add
      ((hc x hx).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by omega))))
      ((he x hx).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by omega))))

theorem height (A : Config) : ∃ P : ℕ[X], ∀ n p m : ℕ, 0 < n → 0 < p →
    ∀ a : Data n p m ℚ, (inputLength a + 1)*A.limit n p m + 2 ≤ P.eval (inputLength a) := by
  refine ⟨(X+1)*(C A.coefficient * (1+3*X)^A.degree) + 2,fun n p m hn hp a => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := dims_le a hn hp
  have he : extent n p m ≤ 1+3*inputLength a := by unfold extent;omega
  simp only [Config.limit,eval_add,eval_X,eval_one,eval_mul,eval_C,eval_pow,
    eval_ofNat]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _))) _

end BudgetInt
end Rank2.Synth
