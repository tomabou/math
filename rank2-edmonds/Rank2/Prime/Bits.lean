import Rank2.Prime.Ramp

/-! The pattern of nonzero diagonal defects is a homogeneous Naji solution. Hence it is constant by start vertex on the nonedges of a prime graph. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}

open Internal.Naji
open scoped Classical

def bit (W : Cells m K) (i j : Fin m) : ZMod 2 := if defect W i j = 0 then 0 else 1

@[simp] theorem bit_zero (W : Cells m K) (i j : Fin m) : bit W i j = 0 ↔ defect W i j = 0 := by
  by_cases h : defect W i j = 0 <;> simp [bit,h]

theorem bits_iff (W : Cells m K) (i j k l : Fin m) :
    bit W i j = bit W k l ↔ (defect W i j = 0 ↔ defect W k l = 0) := by
  by_cases h : defect W i j = 0 <;> by_cases h' : defect W k l = 0 <;> simp [bit,h,h']

theorem angle_iff (he : Edge W i k) (hf : Edge W j k) (ha : angle W i j k = 0) :
    gap W i j = 0 ↔ gap W j i = 0 := by
  unfold angle at ha
  constructor
  · intro h
    rw [h,mul_zero,add_zero] at ha
    exact (mul_eq_zero.mp ha).resolve_left he
  · intro h
    rw [h,mul_zero,zero_add] at ha
    exact (mul_eq_zero.mp ha).resolve_left hf

structure Pattern (W : Cells m K) : Prop where
  noedge : ∀ {i j}, Edge W i j → bit W i j = 0
  lines : ∀ {i j k}, Edge W j k → H W i j = 0 → H W i k = 0 → bit W i j = bit W i k
  angles : ∀ {i j k}, i ≠ j → H W i j = 0 → Edge W i k → Edge W j k →
    bit W i j = bit W j i

theorem Silent.pattern (h : Silent W (Support.all m)) : Pattern W := by
  have hw := h.standard
  refine ⟨?_,?_,?_⟩
  · intro i j e
    rw [bit_zero,hw.defect_eq,hw.nogap e]
  · intro i j k e hn hm
    rw [bits_iff,hw.defect_eq,hw.defect_eq,h.line_eq rfl rfl rfl hn hm e]
  · intro i j k _ hn he hf
    rw [bits_iff,hw.defect_eq,hw.defect_eq]
    exact angle_iff he hf (h.angle_zero rfl rfl rfl hn he hf)

theorem Pattern.naji (hw : Pattern W) (hs : ∀ i j, Edge W i j → Edge W j i) :
    Eqns (Edge W) (bit W) 0 := by
  refine ⟨?_,?_,?_⟩
  · intro i j he
    rw [hw.noedge he,hw.noedge (hs _ _ he),sub_self]
  · intro i j k he hi hj
    exact hw.lines he (not_not.mp hi) (not_not.mp hj)
  · intro i j k h hn he hf
    rw [hw.noedge (hs _ _ he),hw.noedge (hs _ _ hf),
      hw.angles h (not_not.mp hn) he hf,sub_self,zero_add,sub_self]

theorem naji_defect (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m))
    (hv : Vanishes a C b (Support.all m) t) :
    Eqns (Cut.system hl ha).edge (bit (Rect.normal a C b)) 0 := by
  have h := silent hl ha hv
  have ht := h.pattern.naji (fun _ _ he => h.standard.back he)
  have he : Edge (clean (Rect.normal a C b)) = (Cut.system hl ha).edge := by
    funext i j
    rw [Edge,H,clean_H]
    rfl
  have hb : bit (clean (Rect.normal a C b)) = bit (Rect.normal a C b) := by
    funext i j
    simp only [bit,clean_defect]
  rwa [he,hb] at ht

end Rank2.Prime
