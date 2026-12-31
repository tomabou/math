import Rank2.Forest.ExposureForward

/-! Opposite direction of the two-coordinate recovery lemma.
The first shift changes the row seen by the remainder while
scaling the old column, and the second changes the column. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer Internal.Bridge
open scoped Classical Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m} {W : Cells m K} {P : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}


open Rank2.Prime (At AM TM Ray Ext inc ind lhs mid rhs ray)
variable {U : Mid m (Ext K)}


variable {E : Mat2 K}


theorem twice_opposite {A : Col K} {B D : Row K}
    {A' : Col (Ext K)} {B' : Row (Ext K)}
    {A'' : Col (Ext (Ext K))} {B'' : Row (Ext (Ext K))}
    (he : Turn Aᵀ Dᵀ A'ᵀ) (hf : Parallel Bᵀ B'ᵀ) (hg : AM A'' A')
    {Q' : Col (Ext K)} (hh : Turn B' Q' B'')
    (h₁ : A'ᵀ*(E.map (inc K))ᵀ*B'ᵀ = 0)
    (h₂ : A''ᵀ*((E.map (inc K)).map (inc (Ext K)))ᵀ*B''ᵀ = 0) : E = 0 := by
  apply transpose_zero.mp
  exact twice (E := Eᵀ) (B'' := B''ᵀ) (Q' := Q'ᵀ) he hf (trace_transpose hg) hh h₁ h₂

set_option maxHeartbeats 800000 in
theorem Six.backward (h : Six a C b P x r u t k l) (ho : ¬ Minor a C b x r u t k l)
    (he : Fault a C b r x t u E)
    (hk : Fault a C b r x t k 0) (hl : Fault a C b r x l u 0)
    (hkl : Fault a C b r x l k 0) : E = 0 := by
  obtain ⟨U,hU⟩ := ray C (pin k)
  obtain ⟨V,hV⟩ := ray (mid C U) (pin l)
  have h₁ := spin_vanish hU h.vanish h.one
  have h₂ := spin_vanish hV h₁ h.two
  have ha := spin_active hU h.active
  have hb := spin_active hV ha
  have hi := spin_hit hU h.edge
  have hj := spin_hit hV hi
  have hi' := hit_reverse h₁.local_conditions ha h.left h.right hi
  have hx := hit_reverse h.vanish.local_conditions h.active h.left h.right h.edge
  have eu := sample_fact_col hU h.vanish h.active h.one h.right h.left hx he hk
  have el := spin_col_preserves hU h.vanish h.active h.one h.right h.left hx hl hkl
  have ev := sample_fact_row hV h₁ ha h.two h.right h.left hi' eu el
  have hu := single_motion ho _ (Pulse.sample_ray hU)
  have hv := double_motion ho _ _ (Pulse.sample_ray hU) (Pulse.sample_ray hV)
  have ht := (eu.opposite h₁.local_conditions ha h.left h.right h.start h.finish hi).mpr hu
  have hw := (ev.opposite h₂.local_conditions hb h.left h.right h.start h.finish hj).mpr hv
  have hku := hit_reverse h.vanish.local_conditions h.active h.one h.start h.first
  have hlt := hit_reverse h.vanish.local_conditions h.active h.finish h.two h.second
  have hkt := hit_flip h.vanish.local_conditions h.active h.finish h.one
  rw [h.missing,neg_zero] at hkt
  exact twice_opposite (E := E)
    (spin_col hU h.active h.vanish.local_conditions h.start hku)
    (spin_off_row hU h.vanish h.active h.one h.finish hkt)
    (col_at hV _ u)
    (spin_row hV ha h₁.local_conditions h.finish (spin_hit hU hlt)) ht hw

end Rank2.Expose

