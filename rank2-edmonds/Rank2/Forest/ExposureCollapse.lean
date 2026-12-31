import Rank2.Forest.ExposureIsolated

/-! A neighboring column satisfying the pivot identity forces
the isolated column to satisfy it as well. -/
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


theorem Still.collapse (h : Still a C b)
    (e : Isolated (Rect.normal a C b) x r u t) (htl : Edge (Rect.normal a C b) t l)
    (hl : FitsCells (Rect.normal a C b) x r u l) :
    FitsCells (Rect.normal a C b) x r u t := by
  obtain ⟨U,hr⟩ := ray C (pin l)
  have h' := h.spin hr
  have e' := h.isolated hr e
  have hf := h.local_.framed h.active
  have htl' : hit a C b t l ≠ 0 := by rw [h.hit]; exact htl
  have hlt := hit_reverse h.local_ h.active rfl rfl htl'
  have hxr : hit a C b x r ≠ 0 := by rw [h.hit]; exact e.xp
  have hrx := hit_reverse h.local_ h.active rfl rfl hxr
  obtain ⟨hu,hv⟩ := (both_iff (u := u) (t := l) hf rfl rfl rfl rfl hxr hrx).mp hl
  refine (both_iff hf rfl rfl rfl rfl hxr hrx).mpr ⟨?_,?_⟩
  · have he := unframe_fault (u := u) (t := t) hf rfl rfl rfl rfl hxr
    suffices ∀ {E : Mat2 K}, Fault a C b x r u t E → E = 0 by
      rwa [this he] at he
    intro E hE
    have hE' := sample_fact_col hr h.zero h.active rfl rfl rfl hxr hE hu
    have hz := h'.left_zero e' hE'
    by_contra hn
    apply (spin_col hr h.active h.local_ rfl htl').detect (transpose_ne hn)
    change (col (rhs b C U) t)ᵀ * (E.map (inc K))ᵀ = 0
    rw [← Matrix.transpose_mul,hz,Matrix.transpose_zero]
  · have he := unframe_fault (u := t) (t := u) hf rfl rfl rfl rfl hrx
    suffices ∀ {E : Mat2 K}, Fault a C b r x t u E → E = 0 by
      rwa [this he] at he
    intro E hE
    have hE' := sample_fact_row hr h.zero h.active rfl rfl rfl hrx hE hv
    have hz := h'.right_zero e' hE'
    by_contra hn
    exact (spin_row hr h.active h.local_ rfl hlt).detect hn hz

end Rank2.Expose

