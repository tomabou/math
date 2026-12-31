import Rank2.Forest.ExposureFive

/-! A raw shift determines a model with the same scalar parameter as
a shift in the normalized, compensated chart. -/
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


def Snapshot (W : Cells m K) (k : Fin m) (Z : Cells m (Ext K)) :=
  ∃ c, Model (lift (inc K) W) Z k (step (lift (inc K) W) k (ind K)) c

theorem clean_lift (f : K →+* L) (W : Cells m K) :
    clean (lift f W) = lift f (clean W) := by
  funext i j
  ext p q
  fin_cases p <;> fin_cases q <;> simp [lift,delta]

theorem snap (h : Ray C (pin k) U)
    (hf : Framed a b (Support.all m) F G)
    (hl : Local a C b (Support.all m))
    {F' G' : Frames m (Ext K)}
    (hf' : Framed (lhs a C U) (rhs b C U) (Support.all m) F' G') :
    Snapshot (clean (cells F C G)) k (cells F' (mid C U) G') := by
  have h' := Pulse.realize (hf.map (inc K)) (Pulse.sample_ray h)
    (Rank2.Prime.standard (hf.map (inc K)) (hl.map (inc K))) hf'
  rw [Pulse.lift_cells,clean_lift] at h'
  have e : step (lift (inc K) (cells F C G)) k (ind K) =
      step (lift (inc K) (clean (cells F C G))) k (ind K) := by
    simp [Pulse.step,R,lift]
  rw [e] at h'
  exact ⟨_,h'⟩

theorem Snapshot.hidden (h : Snapshot W k Z) (hw : Standard W) (hn : H W i j = 0)
    (hi : Edge W i k) (hj : Edge W j k) (he : H Z i j = 0) :
    Pulse.linear W i j k = 0 ∧ Pulse.quad W i j k = 0 := by
  obtain ⟨c,hm⟩ := h
  have hh := (Pulse.formal_ne W k)
  rw [Pulse.hit hm] at he
  have he' := (mul_eq_zero.mp he).resolve_left hm.nz
  have hl := to_lift (inc K) W
  rw [Pulse.inner (Pulse.lift_standard _ hw) (hl.edge hi) (hl.edge hj),
    lift_H,hn,map_zero,zero_add,Pulse.lift_linear,Pulse.lift_quad] at he'
  exact Pulse.coefficients hh.1 hh.2 he'

theorem Snapshot.spread (h : Snapshot W x Z) (hw : Standard W)
    (hu : H W x u = 0) (ht : H W x t = 0) (he : H W u t = 0)
    (hu' : gap W u t = 0) (ht' : gap W x t = 0) (hd : defect Z u t = 0) :
    Expose.spread W x u t = 0 := by
  obtain ⟨c,hm⟩ := h
  have hv := shifted_gap (x := x) (u := u) (t := t) hm (Pulse.lift_standard _ hw)
    (by rw [lift_H,hu,map_zero]) (by rw [lift_H,ht,map_zero]) (by rw [lift_H,he,map_zero])
    (by rw [lift_gap,hu',map_zero]) (by rw [lift_gap,ht',map_zero])
  rw [gap_clean,hd,zero_mul] at hv
  have hz := (mul_eq_zero.mp hv.symm).resolve_left (Pulse.formal_ne W x).1
  apply (map_eq_zero (inc K)).mp
  simpa only [Expose.spread,lift_gap,map_add,map_sub,map_mul] using! hz

end Rank2.Expose

