import NR53.BatchFit
import NR53.RatioNatural

/-! The integer square root is computed by the earlier scalar scan. Its quotient by the shortest distance controls each batch. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Ordinary.Route.SquareRoot
open Finset Len NR53.Ladder.Bands
variable {F : Type} [Field F] [DecidableEq F] {x : Input F} {a : State F}
  {d r b L j u q t : ℕ} {v : Answer} {y : Fragment} {z : Cursor} {p : Builder F}
  {δ : ℝ} {I : Type*} {T : I → ℝ}

def block (r d : ℕ) := size (Nat.sqrt r) d

theorem range_ok (h : 0 < d) (g : 2 ≤ block a.1.rows d) :
    BatchFit a d (block a.1.rows d) := by
  let P := Nat.sqrt a.1.rows
  let b := block a.1.rows d
  have l : b = P/d := by unfold b P block size at *;omega
  have u : d*b ≤ P := by rw [l];exact Nat.mul_div_le _ _
  have v : b ≤ P := l.trans_le (Nat.div_le_self P _)
  have w : d/2+1 ≤ d := by omega
  have x : d ≤ P := (Nat.le_mul_of_pos_right _ (by change 0 < block a.1.rows d;omega)).trans u
  refine ⟨⟨size_pos _ _,?_⟩,(Nat.pow_le_pow_left (w.trans x) 2).trans (square _),fun _ => g⟩
  rw [← mul_assoc]
  exact (Nat.mul_le_mul ((Nat.mul_le_mul_right _ w).trans u) v).trans (Nat.sqrt_le _)

/-! All prefixes, including short runs with a final unreflected batch. The size of the cutoff is at most the number of rows. -/
def price (r : ℕ) := 250*Real.sqrt r*logFactor r

theorem estimate (hr : 0 < r) (l : L ≤ r)
    (g : t ≤ 12*L*logFactor r ∧ Nat.sqrt r*q ≤ 24*L*logFactor r + 3*Nat.sqrt r^2*logFactor r) :
    2 + 2*(Nat.sqrt r:ℝ) + 2*q + t / Real.sqrt r ≤ price r := by
  let P := Nat.sqrt r
  let k := logFactor r
  have hp : 0 < P := pos hr
  have h₀ : P*(2+2*P+2*q)+t ≤ 250*P^2*k := by
    have a : P*(2+2*P) ≤ 4*P^2 := by nlinarith
    have b : P^2 ≤ P^2*k := Nat.le_mul_of_pos_right _ (logFactor_pos r)
    have c : L*k ≤ 4*(P^2*k) := (Nat.mul_le_mul_right k (l.trans (lower hr))).trans_eq
      (by unfold P;ring)
    change t ≤ 12*L*k ∧ P*q ≤ 24*L*k + 3*P^2*k at g
    obtain ⟨u,v⟩ := g
    rw [mul_add P (2+2*P),show P*(2*q)=2*(P*q) by ring,mul_assoc 250]
    rw [mul_assoc (12:ℕ)] at u
    rw [mul_assoc (24:ℕ),mul_assoc (3:ℕ)] at v
    omega
  have pt : (0:ℝ) < P := by exact_mod_cast hp
  have rt : (0:ℝ) < r := by positivity
  have a : (P:ℝ)*(t/Real.sqrt r) ≤ t := by
    rw [← mul_div_assoc,div_le_iff₀ (Real.sqrt_pos_of_pos rt),mul_comm]
    exact mul_le_mul_of_nonneg_left (sqrt_le _) (Nat.cast_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sqrt_le r) (by norm_num : (0:ℝ) ≤ 250)) (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_left _ pt
  change (P:ℝ)*(2+2*P+2*q+t/Real.sqrt r) ≤ (P:ℝ)*(250*P*k)
  rw [mul_add,show (P:ℝ)*(250*P*k) = 250*P^2*k by ring]
  apply (add_le_add le_rfl a).trans
  exact_mod_cast h₀

end NR53.Ordinary.Route.SquareRoot
