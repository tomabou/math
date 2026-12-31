import Rank2.Prime.TwoShadow

/-! All anchored full labels in characteristic two are bits. -/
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
variable {c : K}

namespace Two
open scoped Classical

theorem artin_add (ht : (2:K) = 0) (x y : K) : artin (x+y) = artin x + artin y := by
  unfold artin
  linear_combination x*y*ht

theorem artin_digit (x : ZMod 2) : artin (digit K x) = 0 := by
  rcases zmod_cases x with rfl|rfl <;> simp [artin]

theorem Agreement.binary {z : Fin m × Bool → ℕ} {a : K}
    (h : Agreement W r t z u a) (hw : Standard W)
    (ht : (2:K) = 0) (hm : Magnitude W r c) (hr : Reduced W p q) :
    Binary W r := by
  have off {i j} (n : Far W i j) : artin (slot W r j i) = artin (u i) := by
    rw [←h.off n,artin_sub ht,artin_add ht,artin_digit,sub_zero]
    simp [artin]
  have hu (i : Fin m) : artin (u i) = 0 := by
    rw [←off (hr.off i),slot,hr.col]
    simp [artin]
  have on {i j} (e : Edge W i j) :
      artin (slot W r i j) + artin (t i) = artin a := by
    have hy := congrArg artin (h.on e)
    simpa only [artin_sub ht,artin_add ht,artin_digit,hu,sub_zero,zero_add] using hy
  intro i j hn
  apply artin_binary (hm.site j)
  change artin (slot W r i j) = 0
  by_cases e : Edge W i j
  · have ha := on (hr.on i)
    rw [slot,hr.row,zero_div,show artin (0:K) = 0 by simp [artin],zero_add] at ha
    exact add_right_cancel ((on e).trans (by rw [zero_add,ha]))
  rw [off (hw.sym (show Far W i j from ⟨hn,not_not.mp e⟩)),hu]

theorem solve (hh : Naji.Homogeneous) (hc : Naji.Circle) (hg : Naji.Prime (Edge W))
    (ht : (2:K) = 0) (hw : Standard W) (hm : Magnitude W r c) (hs : Straight W)
    (he : Exact W r t) (hf : Wedges W) :
    Shadow W ∧ (∀ {p q}, Reduced W p q → Binary W r) := by
  obtain ⟨z,u,a,h⟩ := agree hh hc hg ht (equations ht hm hw hs he hf)
  exact ⟨h.shadow hw ht hm,fun {_ _} h' => h.binary hw ht hm h'⟩

end Two

end Rank2.Prime
