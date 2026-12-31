import Rank2.Forest.ExposureTwice

/-! A failure to expose an interaction minor implies the same
rank-one equation at either intermediate point of a two-coordinate
motion, including after two extensions of the ground field. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer Internal.Bridge
open scoped Classical Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m} {W : Cells m K} {P : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}


variable {z : K} {w : L} {M : Type} [Field M]

theorem single_motion (ho : ¬Minor a C b x r u t k l)
    (f : K →+* L) {U : Mid m L} (hr : Resolves (C.map f) (scales (spike k w)) U) :
    Equal (moveL (C.map f) U (a.map f)) (advance (C.map f) U)
      (moveR (C.map f) U (b.map f)) x r u t := by
  by_contra he
  refine ho ⟨L,_,f,0,w,U,?_,he⟩
  have hz : spike l (0:L) = 0 := by ext i; simp [spike_apply]
  rwa [hz,zero_add]

theorem double_motion (ho : ¬Minor a C b x r u t k l)
    (f : K →+* L) (g : L →+* M) {U : Mid m L} {V : Mid m M} {v : M}
    (hr : Resolves (C.map f) (scales (spike k w)) U)
    (hs : Resolves ((advance (C.map f) U).map g) (scales (spike l v)) V) :
    Equal (moveL ((advance (C.map f) U).map g) V ((moveL (C.map f) U (a.map f)).map g))
      (advance ((advance (C.map f) U).map g) V)
      (moveR ((advance (C.map f) U).map g) V ((moveR (C.map f) U (b.map f)).map g)) x r u t := by
  rw [advance_map,moveL_map,moveR_map,moveL_compose,advance_compose,moveR_compose]
  rw [advance_map] at hs
  have h := resolves_map hr g
  have hv : g ∘ spike k w = spike k (g w) := by
    ext i
    by_cases hi : i=k <;> simp [spike_apply,hi]
  rw [scales_map,hv] at h
  have hh := h.compose hs
  rw [← scales_add,add_comm] at hh
  by_contra he
  exact ho ⟨M,_,g.comp f,v,g w,_,hh,he⟩

end Rank2.Expose

