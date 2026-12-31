import Rank2.Prime.Consistent

/-! Site shears and endpoint feedback preserve normalized equations. -/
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

def cell (p q h r : K) : Mat2 K := !![p,q;h,r]

def turn (W : Cells m K) (f g r : Fin m → K) : Cells m K := fun i j =>
  cell (P W i j + f j - H W i j * r i)
    (Q W i j + g j - g i + P W i j * r j - r i * R W i j - r i * H W i j * r j)
    (H W i j) (R W i j + f i + H W i j * r j)

theorem turn_P (W : Cells m K) (f g r : Fin m → K) (i j : Fin m) :
    P (turn W f g r) i j = P W i j + f j - H W i j * r i := rfl

theorem turn_Q (W : Cells m K) (f g r : Fin m → K) (i j : Fin m) :
    Q (turn W f g r) i j =
      Q W i j + g j - g i + P W i j * r j - r i * R W i j - r i * H W i j * r j := rfl

@[simp] theorem turn_H (W : Cells m K) (f g r : Fin m → K) (i j : Fin m) :
    H (turn W f g r) i j = H W i j := rfl

theorem turn_R (W : Cells m K) (f g r : Fin m → K) (i j : Fin m) :
    R (turn W f g r) i j = R W i j + f i + H W i j * r j := rfl

theorem Standard.turn_gap (h : Standard W) (f g r : Fin m → K) :
    gap (turn W f g r) = gap W := by
  funext i j
  rw [gap,gap,turn_P,turn_R,h.swap i j]
  ring

theorem Standard.turn_positive (h : Standard W) (f g r : Fin m → K) :
    Positive (turn W f g r) = Positive W := by
  funext i
  simp only [Positive,h.turn_gap]

theorem Standard.changed (h : Standard W) (f g r : Fin m → K) : Standard (turn W f g r) := by
  refine ⟨?_,?_,fun i => h.diag i,fun i j => h.swap i j,?_,?_⟩
  · intro i
    change P (turn W f g r) i i = R (turn W f g r) i i
    rw [turn_P,turn_R,h.diag,h.same]
    ring
  · intro i
    change Q (turn W f g r) i i = 0
    rw [turn_Q,h.diag,h.same,h.zeroQ]
    ring
  · intro i j e
    exact sub_eq_zero.mp (show gap (turn W f g r) i j = 0 by rw [h.turn_gap,h.nogap e])
  · intro i j e
    change Q (turn W f g r) j i = -Q (turn W f g r) i j
    rw [turn_Q,turn_Q,h.swap i j,h.reverse e,h.reverse (h.back e),h.opposite e]
    ring

theorem turn_first (h : H W i j = 0) (f g r : Fin m → K) (k : Fin m) :
    first (turn W f g r) i j k = first W i j k := by
  simp only [first,turn_P,turn_R,turn_H,h]
  ring

omit [Field K] in
theorem cells_ext {Z W : Cells m K} (hp : ∀ i j, P W i j = P Z i j) (hq : ∀ i j, Q W i j = Q Z i j)
    (hh : ∀ i j, H W i j = H Z i j) (hr : ∀ i j, R W i j = R Z i j) : W = Z := by
  funext i j
  ext p q
  fin_cases p <;> fin_cases q
  · exact hp i j
  · exact hq i j
  · exact hh i j
  · exact hr i j

theorem turn_turn (W : Cells m K) (f g r u v w : Fin m → K) :
    turn (turn W f g r) u v w = turn W (f+u) (g+v+f*w) (r+w) := by
  apply cells_ext <;> intro i j <;>
    simp only [turn_P,turn_Q,turn_H,turn_R,Pi.add_apply,Pi.mul_apply] <;> ring

theorem turn_zero (W : Cells m K) : turn W 0 0 0 = W := by
  apply cells_ext <;> intro i j <;> simp [turn_P,turn_Q,turn_R]

theorem turn_undo (W : Cells m K) (f g r : Fin m → K) :
    turn (turn W f g r) (-f) (-g+f*r) (-r) = W := by
  rw [turn_turn,add_neg_cancel,add_neg_cancel,←add_assoc,add_neg_cancel,zero_add,
    mul_neg,add_neg_cancel,turn_zero]

theorem Half.changed (hs : Half W) (h : Standard W) (f g r : Fin m → K) :
    Half (turn W f g r) := by
  constructor
  · intro i j e
    rw [h.turn_positive]
    exact hs.separated e
  · intro i j hn
    rw [h.turn_positive,h.turn_gap]
    exact hs.on hn

end Rank2.Prime
