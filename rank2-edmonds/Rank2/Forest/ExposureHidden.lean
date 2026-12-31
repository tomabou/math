import Rank2.Forest.ExposureSnapshot

/-! When a pair stays missing through a formal motion of a
common neighbor, the two coefficient identities yield a wedge.
No nonzero defect on this pair is needed. -/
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


theorem linear_first (hw : Standard W) (hn : H W i j = 0) (e : Edge W i k) :
    Pulse.linear W i j k = first W i j k := by
  rw [Pulse.linear,first,hn,hw.swap j k,hw.reverse e]
  ring

theorem cell_det (W : Cells m K) (i j) :
    (W i j).det = P W i j * R W i j - Q W i j * H W i j := Matrix.det_fin_two _

theorem quad_third (hw : Standard W) (hn : H W i j = 0)
    (e : Edge W i k) (f : Edge W j k) :
    Pulse.quad W i j k = P W j k * first W i j k - H W i k * H W j k * third W i j k := by
  rw [Pulse.quad,Rank2.Prime.path_eq,cell_det,cell_det,first,third,hn,
    hw.swap i k,hw.swap j k,hw.reverse (hw.back e),hw.reverse (hw.back f),hw.opposite f,
    ←hw.reverse f]
  linear_combination -H W j k * (P W i k - P W j k) * Rank2.Prime.scale_sigma e j

theorem Snapshot.terms (h : Snapshot W k Z) (hw : Standard W) (hn : H W i j = 0)
    (hi : Edge W i k) (hj : Edge W j k) (he : H Z i j = 0) :
    first W i j k = 0 ∧ third W i j k = 0 := by
  obtain ⟨hl,hq⟩ := h.hidden hw hn hi hj he
  rw [linear_first hw hn hi] at hl
  rw [quad_third hw hn hi hj,hl,mul_zero,zero_sub,neg_eq_zero] at hq
  exact ⟨hl,(mul_eq_zero.mp hq).resolve_left (mul_ne_zero hi hj)⟩

theorem Snapshot.wedge (h : Snapshot W k Z) (hw : Standard W)
    (hn : H W i j = 0) (hi : Edge W i k) (hj : Edge W j k)
    (he : H Z i j = 0) (he' : H Z j i = 0) :
    Wedge W i j k := by
  obtain ⟨hl,hq⟩ := h.terms hw hn hi hj he
  exact ⟨hi,hj,hl,hq,(h.terms hw (hw.noEdge hn) hj hi he').2⟩

end Rank2.Expose

