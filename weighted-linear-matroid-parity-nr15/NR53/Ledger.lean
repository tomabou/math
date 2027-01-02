import NR53.Route
import NR53.ServiceFee

/-! Each loop has a real budget, derived from its own sequence of
offers. Both the exit and the inert iterations are included. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Elim
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p} {B J K R : Selection p}
  {S T U : Selection r} {q t d m L P : ℕ}
namespace Route
variable {x : Input F} {b u v : Answer} {f : Service F} {y : Fragment}
variable [DecidableEq F] {W : Input F → ℝ} {s : ℝ} {I : Type*} {Z : I → ℝ}

def billStep (W : Input F → ℝ) (f : Service F) (x : Input F) (b : Answer) (L j : ℕ) :=
  1 + spend f x b L (path f x b L j) * W x

def billLoop (W : Input F → ℝ) (f : Service F) (x : Input F) (b : Answer) (L : ℕ) :=
  W x + ∑ j ∈ range x.rows, billStep W f x b L j

namespace Charged
variable (z : Charged s W f)
include z

theorem allow (a : 0 < x.rows) (b : Answer) (L j : ℕ) : 1 ≤ billStep W f x b L j := by
  unfold billStep
  apply le_add_of_nonneg_right
  apply mul_nonneg _ (zero_le_one.trans (z.one a))
  unfold spend
  split
  · exact le_rfl
  · exact zero_le_one.trans (use_pos _ _ _ _ _)

theorem startBill (a : 0 < x.rows) (b : Answer) (L : ℕ) : W x ≤ billLoop W f x b L :=
  le_add_of_nonneg_right (sum_nonneg (fun i _ => zero_le_one.trans (z.allow a b L i)))

theorem pays (v : Valid (x,b)) (a : 0 < x.rows) (L : ℕ) :
    ∃ q t, Stage (f.capacity x.rows) x b L x.rows (path f x b L x.rows) q t ∧
      billLoop W f x b L ≤ (2 + 2*(f.capacity x.rows:ℝ) + 2*q + t / Real.sqrt x.rows) * W x := by
  obtain ⟨q,t,y,h⟩ := travelled v a f L x.rows
  refine ⟨q,t,y,?_⟩
  have g : (2:ℝ) + ledger (f.capacity x.rows) x.rows (path f x b L x.rows) q t ≤ (2 + 2*(f.capacity x.rows:ℝ) + 2*q + t / Real.sqrt x.rows) := by
    unfold ledger
    split <;> linarith [Nat.cast_nonneg (α := ℝ) (f.capacity x.rows)]
  have k := mul_le_mul_of_nonneg_right
    ((add_le_add le_rfl h).trans g) (zero_le_one.trans (z.one a))
  unfold billLoop billStep
  rw [sum_add_distrib,← sum_mul,sum_const,card_range,nsmul_eq_mul,mul_one]
  linarith [z.rows a]

theorem paid_all (cap : f.capacity = cubefloor) (v : Valid (x,b)) (a : 0 < x.rows) :
    billLoop W f x b x.rows ≤ 490*(x.rows:ℝ)^((2:ℝ)/3)*logFactor x.rows*W x := by
  obtain ⟨q,t,w,h⟩ := z.pays v a x.rows
  rw [cap] at w h
  exact h.trans (mul_le_mul_of_nonneg_right (w.tour.all a) (zero_le_one.trans (z.one a)))

end Charged
end Route
end NR53.Ordinary
