import Rank2.Forest.ExposureHidden

/-! One-site stability forces equality of the boundary entries
on every connected set of nonneighbors. -/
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


theorem lift_first (f : K →+* L) (W : Cells m K) (i j k) :
    first (lift f W) i j k = f (first W i j k) := by simp [first,lift,H,P,R]

theorem Snapshot.rim (h : Snapshot W u Z) (hw : Standard W)
    (hu : H W u t = 0) (hr : H W r t = 0)
    (e : Edge W u r) (he : H Z r t = 0) :
    first W u t r = 0 := by
  obtain ⟨c,hm⟩ := h
  rw [Pulse.hit hm] at he
  have he' := (mul_eq_zero.mp he).resolve_left hm.nz
  have hl := to_lift (inc K) W
  have hh : H (lift (inc K) W) t u = 0 := by rw [lift_H,hw.noEdge hu,map_zero]
  rw [Pulse.border (Pulse.lift_standard _ hw) (hl.edge (hw.back e)) hh,
    lift_H,hr,map_zero,mul_zero,zero_add,lift_first] at he'
  exact (map_eq_zero _).mp ((mul_eq_zero.mp ((mul_eq_zero.mp he').resolve_left
    (hm.nonzeroB hh))).resolve_left (Pulse.formal_ne W u).1)

theorem Snapshot.wall (h : Snapshot W u Z) (hw : Silent W s)
    (su : s u = true) (st : s t = true) (sr : s r = true)
    (hu : H W u t = 0) (hr : H W r t = 0)
    (e : Edge W u r) (he : H Z r t = 0) :
    P W u t = P W r t ∧ R W t u = R W t r := by
  have hp := Rank2.Prime.invariant_P e hr (h.rim hw.standard hu hr e he)
  have hd := hw.line_eq st su sr (hw.standard.noEdge hu) (hw.standard.noEdge hr) e
  rw [gap,gap,hp] at hd
  exact ⟨hp.symm,sub_left_inj.mp hd⟩

end Rank2.Expose

