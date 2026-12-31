import Rank2.Prime.BinaryOdd

/-! Artin–Schreier projection rigidifies the labels in characteristic two. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}
variable {f g r u v w : Fin m → K} {Z : Cells m K}

open scoped Matrix
variable {p q : Fin m → Fin m}

def artin (x : K) := x^2 - x
theorem negative (ht : (2:K) = 0) (x : K) : -x = x :=
  neg_eq_of_add_eq_zero_left (by rw [←two_mul,ht,zero_mul])

theorem char_sq (ht : (2:K) = 0) {x y : K} (h : x^2 = y^2) : x = y :=
  (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id (fun e => e.trans (negative ht _))

theorem artin_sub (ht : (2:K) = 0) (x y : K) : artin (x-y) = artin x - artin y := by
  unfold artin
  linear_combination (y^2 - x*y) * ht

theorem artin_step (ht : (2:K) = 0) (x : K) : artin (x-1) = artin x := by
  rw [artin_sub ht,show artin (1:K) = 0 by simp [artin],sub_zero]

theorem artin_zero {x : K} (h : artin x = 0) : x = 0 ∨ x = 1 := by
  have : x*(x-1) = 0 := by unfold artin at h; linear_combination h
  exact (mul_eq_zero.mp this).imp_right sub_eq_zero.mp

theorem artin_binary {x y : K} (hy : y ≠ 0) (h : artin (x/y) = 0) : x = 0 ∨ x = y := by
  rcases artin_zero h with e|e
  · exact .inl ((div_eq_zero_iff.mp e).resolve_right hy)
  · exact .inr ((div_eq_one_iff_eq hy).mp e)

def pointLabel (W : Cells m K) (r : Fin m → K) (i j : Fin m) := P W j i / r i

theorem add_wedge (h : Standard W) (hf : First W)
    (hm : HalfMagnitude W r) (ht : (2:K) = 0) (hi : Positive W i)
    (e : Edge W i k) (g : Edge W j k) (hn : Far W i j) :
    pointLabel W r i k - pointLabel W r i j - 1 =
      pointLabel W r j k - pointLabel W r j i := by
  have hh := (bridge h e g).mp (hf hn)
  have hd : R W i j - P W j i = r i := char_sq ht (hm.off hn hi)
  rw [div_eq_div_iff e g,char_sq ht (hm.on e),char_sq ht (hm.on g)] at hh
  simp only [pointLabel]
  have h₁ := hm.site i
  have h₂ := hm.site j
  have h₃ := hm.site k
  field_simp
  apply mul_right_cancel₀ h₃
  linear_combination hh + r j*r k*hd

end Rank2.Prime
