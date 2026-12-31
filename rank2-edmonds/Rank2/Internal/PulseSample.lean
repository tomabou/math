import Rank2.Internal.PulseExtend

/-! A generic motion in one coordinate. It preserves all old edges and all old defects. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Pulse
open Cut (src snk line column Row Col)
open Rank2.Prime (P Q H R Edge Far gap Standard clean feedback Silent Locked)
open Transfer Pencil Bridge
open scoped Matrix
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k l : Fin m}
    {s u x y : K} {F G F' G' : Frames m K} {f : Fin m → Row K}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {M D E T : Mat2 K}
open Rank2.Prime (Full Half Balanced Positive Ray Ext inc ind point AM At Taylor)
variable {L : Type} [Field L] {D : Cells m L} {g : K →+* L}

open Rank2.Prime (lhs rhs mid upper lower newCells at_framed at_cells at_defect)
variable {U : Mid m (Ext K)}

theorem sample_ray (hr : Ray C (pin k) U) :
    Resolves (C.map (inc K)) (scales (spike k (ind K))) U := by
  have h := hr.resolves
  rw [pin_eq,←Rank2.Prime.point_scales] at h
  have e : point (fun j => if j = k then (1:K) else 0) = spike k (ind K) := by
    ext i
    by_cases hi : i = k <;> simp [point,spike_apply,hi]
  rw [e] at h; exact h

theorem sample_zero (hr : Ray C (pin k) U) {t} (hv : Vanishes a C b (Support.all m) t) :
    Vanishes (lhs a C U) (mid C U) (rhs b C U) (Support.all m) 0 := by
  rw [pin_eq] at hr
  exact hr.moved hv (fun _ h => by cases h)

theorem sample_framed (hr : Ray C (pin k) U) (hf : Framed a b (Support.all m) F G)
    {t} (hv : Vanishes a C b (Support.all m) t) :
    Framed (lhs a C U) (rhs b C U) (Support.all m)
      (upper F (lhs a C U) (rhs b C U)) (lower G (lhs a C U) (rhs b C U)) :=
  at_framed hf (hr.left a).at_zero (hr.right b).at_zero (sample_zero hr hv).local_conditions

theorem sample_includes (hr : Ray C (pin k) U) (hf : Framed a b (Support.all m) F G)
    (hw : Standard (cells F C G)) :
    Includes (cells F C G) (clean (newCells F G (lhs a C U) (mid C U) (rhs b C U))) := by
  have ha := (hr.left a).at_zero
  have hb := (hr.right b).at_zero
  have hc := hr.center.at_zero
  constructor
  · intro i j hij
    unfold Edge H
    rw [Rank2.Prime.clean_H]
    exact (at_cells hf ha hc hb rfl rfl 1 0).nonzero hij
  · intro i j hn
    rw [← hw.defect_eq] at hn
    have hh := (at_defect hf ha hc hb rfl rfl).nonzero hn
    simpa [gap,P,R,defect] using hh

theorem formal_ne (W : Cells m K) (k) :
    step (lift (inc K) W) k (ind K) ≠ 0 ∧ Rank2.Prime.At (step (lift (inc K) W) k (ind K)) 0 := by
  have hu := (Taylor.var K).at_zero
  have he : ind K ≠ 0 := fun h => one_ne_zero ((Taylor.var K).vanishing h).2.1
  have hd : Rank2.Prime.At (1 - ind K * R (lift (inc K) W) k k) 1 := by
    have hh := (Rank2.Prime.At.one K).sub (hu.mul (Rank2.Prime.At.const (R W k k)))
    simpa [R,lift] using hh
  exact ⟨div_ne_zero he (hd.nonzero one_ne_zero), by simpa [step] using hu.div hd one_ne_zero⟩

structure Sample (W : Cells m K) (Z : Cells m (Ext K)) (k : Fin m) : Prop where
  silent : Silent Z (Support.all m)
  keeps : Includes W Z
  forward : Model (lift (inc K) W) Z k (step (lift (inc K) W) k (ind K)) 1
  reverse : Turn Z (lift (inc K) W) k

theorem sampled (hr : Ray C (pin k) U) (hf : Framed a b (Support.all m) F G)
    (hw : Standard (cells F C G)) {t} (hv : Vanishes a C b (Support.all m) t) :
    Sample (cells F C G) (clean (newCells F G (lhs a C U) (mid C U) (rhs b C U))) k := by
  have hf' := sample_framed hr hf hv
  have hn := silent hf' (sample_zero hr hv)
  have hh := lift_standard (inc K) hw
  rw [←lift_cells] at hh
  have he := clean_eq hh
  have hy : ratio (cells (mapFrames (inc K) F) (C.map (inc K)) (mapFrames (inc K) G))
      k (ind K) = 1 := by
    simp [ratio,Rank2.Prime.feedback,hh.delta,line]
  have ha := realize (hf.map (inc K)) (sample_ray hr) (he.symm ▸ hh) hf'
  have hb := (pair (hf.map (inc K)) (sample_ray hr) hf' (he.symm ▸ hh) hn.standard).2
  rw [hy,he,lift_cells] at ha
  rw [he,lift_cells] at hb
  exact ⟨hn,sample_includes hr hf hw,ha.cleaner,hb⟩

theorem sample (h : Silent W (Support.all m)) (k : Fin m) :
    ∃ Z : Cells m (Ext K), Sample W Z k := by
  obtain ⟨a,C,b,F,G,t,hf,hv,he⟩ := h.witness
  obtain ⟨U,hr⟩ := Rank2.Prime.ray C (pin k)
  subst W
  exact ⟨_,sampled hr hf h.standard hv⟩

end Rank2.Internal.Pulse
