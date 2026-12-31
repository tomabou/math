import Rank2.Prime.Reduce

/-! After anchoring, centered affine labels leave only two choices in odd characteristic. -/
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

def ActiveRoots (W : Cells m K) (p : Fin m → Fin m) (r : Fin m → K) :=
  ∀ i, Positive W i → gap W i (p i) = r i

theorem active_roots (W : Cells m K) (p q : Fin m → Fin m) :
    ActiveRoots W p (factors W p q) :=
  fun i hi => by rw [factors,ite_eq_left hi]

theorem ActiveRoots.changed (h : ActiveRoots W p u) (hw : Standard W)
    (f g r : Fin m → K) : ActiveRoots (turn W f g r) p u := by
  intro i
  rw [hw.turn_positive,hw.turn_gap]
  exact h i

theorem half_choices {x y z : K} (ht : (2:K) ≠ 0)
    (he : x + y/2 = z/2) (hs : y^2 = z^2) : x = 0 ∨ x = z := by
  have hh : 2*x+y=z := by
    have hf := congrArg (fun a : K => 2*a) he
    simpa only [mul_add,mul_div_cancel₀ _ ht] using hf
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with e|e
  · left
    apply mul_left_cancel₀ ht
    linear_combination hh-e
  · right
    apply mul_left_cancel₀ ht
    linear_combination hh-e

theorem HalfMagnitude.division (h : HalfMagnitude W r) (e : Edge W i k)
    (g : Edge W j k) : (H W i k * r j / H W j k) ^ 2 = r i ^ 2 := by
  rw [div_pow,div_eq_iff (pow_ne_zero 2 g),mul_pow,h.on e,h.on g]
  ring

theorem active_odd (hs : Half W) (hw : Standard W) (hc : Spokes W (Positive W))
    (hr : Reduced W p q) (hm : HalfMagnitude W r) (ha : ActiveRoots W p r)
    (ht : (2 : K) ≠ 0) (hi : Positive W i) (hne : i ≠ k) :
    P W k i = 0 ∨ P W k i = r i := by
  by_cases e : Edge W i k
  · have g := hw.back (hr.on k)
    have hq := (hs.same g e).mpr hi
    have hh := SideLabels.offset hc hi e g (hr.off i) (hr.off (q k))
    rw [centered,centered,hr.col,hr.col,zero_add,zero_add,ha i hi,ha _ hq,hr.row,
      div_eq_div_iff e g] at hh
    apply half_choices ht _ (hm.division e g)
    have hv := (show H W (q k) k ≠ 0 from g)
    field_simp
    field_simp at hh
    linear_combination hh
  have hn : Far W i k := ⟨hne,not_not.mp e⟩
  have hh := SideLabels.rigid hc hi hn (hr.off i)
  rw [centered,centered,hr.col,zero_add,ha i hi] at hh
  exact half_choices ht hh (hm.off hn hi)

end Rank2.Prime
