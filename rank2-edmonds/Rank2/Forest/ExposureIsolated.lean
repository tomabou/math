import Rank2.Forest.ExposureSites

/-! A vertex with no neighbors among the two leaves and the pivot
forces the boundary error to kill one terminal in each direction. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer Internal.Bridge
open scoped Classical Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m} {W : Cells m K} {s : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}


open Rank2.Prime (Edge H P Q R gap Standard Locked angle sigma first third Silent clean)

open Rank2.Prime (At AM TM Ray Ext inc ind lhs mid rhs ray)
variable {U : Mid m (Ext K)}


open Internal.Pulse (lift lift_H lift_gap to_lift step Model)
variable {Z : Cells m (Ext K)}


structure Isolated (W : Cells m K) (x r u t : Fin m) : Prop where
  xp : Edge W x r
  up : Edge W u r
  xt : H W x t = 0
  ut : H W u t = 0
  rt : H W r t = 0

theorem Still.isolated (h : Still a C b) (hr : Ray C (pin k) U)
    (e : Isolated (Rect.normal a C b) x r u t) :
    Isolated (Rect.normal (lhs a C U) (mid C U) (rhs b C U)) x r u t := by
  have hn (i j) (he : Edge (Rect.normal a C b) i j) :
      Edge (Rect.normal (lhs a C U) (mid C U) (rhs b C U)) i j := by
    unfold Edge H at *
    rw [←(h.step hr).hit]; rw [←h.hit] at he
    exact spin_hit hr he
  exact ⟨hn _ _ e.xp,hn _ _ e.up,h.absent hr e.xt,h.absent hr e.ut,h.absent hr e.rt⟩

theorem isolated_forward (e : Isolated W x r u t) (hp : P W u t = P W x t) :
    residual W x r u t * (src : Col K) = 0 := by
  have hu := e.ut
  have hx := e.xt
  unfold H at hu hx
  unfold P at hp
  ext i j
  fin_cases i <;> simp [residual,form,src,Matrix.mul_apply,hp,hu,hx]

theorem isolated_backward (_ : Isolated W x r u t) (hp : R W t u = R W t x)
    (hu : H W t u = 0) (hx : H W t x = 0) :
    (snk : Row K) * residual W r x t u = 0 := by
  unfold H at hu hx
  unfold R at hp
  ext i j
  fin_cases j <;> simp [residual,form,snk,Matrix.mul_apply,hp,hu,hx]

variable {E : Mat2 K}

theorem Still.left_zero (h : Still a C b)
    (e : Isolated (Rect.normal a C b) x r u t) (hf : Fault a C b x r u t E) :
    E * col b t = 0 := by
  have ha := h.local_.framed h.active
  have he : hit a C b x r ≠ 0 := by rw [h.hit]; exact e.xp
  have hu := (h.wall e.ut e.rt e.up).1
  have hx := (h.wall e.xt e.rt e.xp).1
  erw [hf.unique (unframe_fault ha rfl rfl rfl rfl he),Matrix.mul_assoc,frame_src ha,
    Matrix.mul_assoc,isolated_forward e (hu.trans hx.symm),Matrix.mul_zero]

theorem Still.right_zero (h : Still a C b)
    (e : Isolated (Rect.normal a C b) x r u t) (hf : Fault a C b r x t u E) :
    row a t * E = 0 := by
  have ha := h.local_.framed h.active
  have he : hit a C b r x ≠ 0 :=
    hit_reverse h.local_ h.active rfl rfl (by rw [h.hit]; exact e.xp)
  have hu := (h.wall e.ut e.rt e.up).2
  have hx := (h.wall e.xt e.rt e.xp).2
  have hn (i) (hi : H (Rect.normal a C b) i t = 0) : H (Rect.normal a C b) t i = 0 := by
    unfold H at *
    rw [←h.hit,hit_flip h.local_ h.active rfl rfl,h.hit,hi,neg_zero]
  erw [hf.unique (unframe_fault ha rfl rfl rfl rfl he),←Matrix.mul_assoc,←Matrix.mul_assoc,
    frame_snk ha,isolated_backward e (hu.trans hx.symm) (hn _ e.ut) (hn _ e.xt),Matrix.zero_mul]

end Rank2.Expose

