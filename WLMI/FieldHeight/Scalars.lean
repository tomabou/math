import WLMI.FieldHeight.Expressions
import WLMI.Extension.Coordinates

/-! # Degree bookkeeping for the companion-matrix arithmetic -/
noncomputable section
namespace WLMI.FieldHeight
open PivotBits Height WLMI.Uniform WLMI.Uniform.Rational Scalar Matrix Finset
variable {S : ℚ → Prop} {a b k n d : ℕ} {M : Gauss.Sq ℚ d} {v : Raw ℚ d}

theorem of_binary (k n : ℕ) (h : n < 2^k) : Expression S (2*k) n := by
  induction k generalizing n with
  | zero =>
    rw [show n = 0 by simpa using h,Nat.cast_zero,mul_zero]
    exact Expression.zero
  | succ k ih =>
    rw [pow_succ] at h
    have hm := ih (n/2) (by omega)
    have ht : Expression S 0 ↑(n%2) := by
      rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with h₀|h₁
      · rw [h₀,Nat.cast_zero]; exact Expression.zero
      · rw [h₁,Nat.cast_one]; exact Expression.one
    have he : (n : ℚ) = ↑(n/2) + ↑(n/2) + ↑(n%2) := by
      exact_mod_cast (show n = n/2 + n/2 + n%2 by omega)
    rw [he,Nat.mul_succ]
    exact (hm.add hm).add (ht.mono (Nat.zero_le _))

def coeffCost (d : ℕ) := 2*(3*d+2)

theorem companion (S : ℚ → Prop) (c : Uniform.Ticket d) (i j : Fin d) :
    Expression S (coeffCost d) (Uniform.companion ℚ c i j) := by
  rw [Uniform.companion,Matrix.of_apply]
  split
  · have hl := (c i).isLt
    have hh : 4*(c i).val + 2 < 2^(3*d+2) := by rw [pow_add]; omega
    have ht := of_binary (S:=S) _ _ hh
    simpa [coeffCost,Uniform.adjust] using ht
  split
  · exact Expression.one.mono (Nat.zero_le _)
  · exact Expression.zero.mono (Nat.zero_le _)

theorem vec_sum (h : ∀ i j, Expression S a (M i j))
    (hv : ∀ i, Expression S b (v i)) (i : Fin d) (s : Finset (Fin d)) :
    Expression S (a+b+s.card) (∑ j ∈ s, M i j * v j) :=
  (syntaxGauge S).sum_bound (b:=a+b) s (fun j _ => (h i j).mul (hv j))

theorem matvec (h : ∀ i j, Expression S a (M i j))
    (hv : ∀ i, Expression S b (v i)) (i : Fin d) :
    Expression S (a+b+d) (M.mulVec v i) := by
  simpa only [card_univ,Fintype.card_fin,mulVec,dotProduct] using vec_sum h hv i univ

theorem orbits (h : ∀ i j, Expression S a (M i j))
    (hv : ∀ i, Expression S b (v i)) (m : ℕ) (i : Fin d) :
    Expression S (b+m*(a+d)) (orbit M v m i) := by
  induction m generalizing i with
  | zero => rw [orbit,zero_mul,add_zero]; exact hv i
  | succ m ih =>
    rw [orbit,show b+(m+1)*(a+d) = a+(b+m*(a+d))+d by ring]
    exact matvec h ih i

theorem act_bound (h : ∀ i j, Expression S a (M i j))
    (hv : ∀ i, Expression S b (v i)) (i j : Fin d) :
    Expression S (b+d*(a+d)) (act M v i j) := by
  rw [Uniform.act,Matrix.of_apply,Uniform.Rational.column]
  exact (orbits h hv _ _).mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ j.isLt.le) _)

end WLMI.FieldHeight
