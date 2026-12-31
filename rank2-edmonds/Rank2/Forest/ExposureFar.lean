import Rank2.Forest.ExposureProject

/-! Recover a neighboring interaction at the final chart by
transporting projection tests from a formal intermediate point.
This does not require any vanished pivot identities to survive. -/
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


theorem Mature.away {a' : Left m K} {C' : Mid m K} {b' : Right m K}
    (g : Mature a C b a' C' b')
    (e : Isolated (Rect.normal a' C' b') x r u t)
    (ex : Edge (Rect.normal a C b) x r) (htl : Edge (Rect.normal a C b) t l)
    (hl : FitsCells (Rect.normal a C b) x r u l) :
    FitsCells (Rect.normal a C b) x r u t := by
  obtain ⟨U,hr⟩ := ray C (pin l)
  have h := g.base
  have hf := h.local_.framed h.active
  have htl' : hit a C b t l ≠ 0 := by rw [h.hit]; exact htl
  have hlt := hit_reverse h.local_ h.active rfl rfl htl'
  have hxr : hit a C b x r ≠ 0 := by rw [h.hit]; exact ex
  have hrx := hit_reverse h.local_ h.active rfl rfl hxr
  obtain ⟨hu,hv⟩ := (both_iff (u := u) (t := l) hf rfl rfl rfl rfl hxr hrx).mp hl
  refine (both_iff hf rfl rfl rfl rfl hxr hrx).mpr ⟨?_,?_⟩
  · have he := unframe_fault (u := u) (t := t) hf rfl rfl rfl rfl hxr
    suffices ∀ {E : Mat2 K}, Fault a C b x r u t E → E = 0 by
      rwa [this he] at he
    intro E hE
    have hE' := sample_fact_col hr h.zero h.active rfl rfl rfl hxr hE hu
    have hp := spin_pivot hr h.zero h.active rfl rfl rfl hxr
    have he' : core (lhs a C U) (mid C U) (rhs b C U) x r u t * col (rhs b C U) t = 0 :=
      g.enter e (Pulse.sample_ray hr)
    rw [hE'.core_eq hp,Matrix.smul_mul] at he'
    have hz := (smul_eq_zero.mp he').resolve_left (pivot_iff.mp hp)
    by_contra hn
    apply (spin_col hr h.active h.local_ rfl htl').detect (transpose_ne hn)
    change (col (rhs b C U) t)ᵀ * (E.map (inc K))ᵀ = 0
    rw [← Matrix.transpose_mul,hz,Matrix.transpose_zero]
  · have he := unframe_fault (u := t) (t := u) hf rfl rfl rfl rfl hrx
    suffices ∀ {E : Mat2 K}, Fault a C b r x t u E → E = 0 by
      rwa [this he] at he
    intro E hE
    have hE' := sample_fact_row hr h.zero h.active rfl rfl rfl hrx hE hv
    have hp := spin_pivot hr h.zero h.active rfl rfl rfl hrx
    have he' : row (lhs a C U) t * core (lhs a C U) (mid C U) (rhs b C U) r x t u = 0 :=
      g.leave e (Pulse.sample_ray hr)
    rw [hE'.core_eq hp,Matrix.mul_smul] at he'
    have hz := (smul_eq_zero.mp he').resolve_left (pivot_iff.mp hp)
    by_contra hn
    exact (spin_row hr h.active h.local_ rfl hlt).detect hn hz

end Rank2.Expose

