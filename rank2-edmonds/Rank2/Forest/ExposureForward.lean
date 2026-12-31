import Rank2.Forest.ExposureRays

/-! First direction of the two-coordinate recovery lemma.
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


structure Six (a : Left m K) (C : Mid m K) (b : Right m K) (P : Support m)
    (x r u t k l : Fin m) : Prop where
  vanish : Vanishes a C b P 0
  active : Active a b P
  left : P x = true
  right : P r = true
  start : P u = true
  finish : P t = true
  one : P k = true
  two : P l = true
  edge : hit a C b x r ≠ 0
  first : hit a C b k u ≠ 0
  second : hit a C b t l ≠ 0
  missing : hit a C b t k = 0

variable {E : Mat2 K}

set_option maxHeartbeats 800000 in
theorem Six.forward (h : Six a C b P x r u t k l) (ho : ¬ Minor a C b x r u t k l)
    (he : Fault a C b x r u t E)
    (hk : Fault a C b x r k t 0) (hl : Fault a C b x r u l 0)
    (hkl : Fault a C b x r k l 0) : E = 0 := by
  obtain ⟨U,hU⟩ := ray C (pin k)
  obtain ⟨V,hV⟩ := ray (mid C U) (pin l)
  have h₁ := spin_vanish hU h.vanish h.one
  have h₂ := spin_vanish hV h₁ h.two
  have ha := spin_active hU h.active
  have hb := spin_active hV ha
  have hi := spin_hit hU h.edge
  have hj := spin_hit hV hi
  have eu := sample_fact_row hU h.vanish h.active h.one h.left h.right h.edge he hk
  have el := spin_row_preserves hU h.vanish h.active h.one h.left h.right h.edge hl hkl
  have ev := sample_fact_col hV h₁ ha h.two h.left h.right hi eu el
  have hu := single_motion ho _ (Pulse.sample_ray hU)
  have hv := double_motion ho _ _ (Pulse.sample_ray hU) (Pulse.sample_ray hV)
  have ht := (eu.test (h₁.local_conditions.framed ha) h.left h.right h.start h.finish hi).mpr hu
  have hw := (ev.test (h₂.local_conditions.framed hb) h.left h.right h.start h.finish hj).mpr hv
  exact twice (spin_row hU h.active h.vanish.local_conditions h.start h.first)
    (spin_off_col hU h.vanish h.active h.one h.finish h.missing)
    (row_at hV _ u) (spin_col hV ha h₁.local_conditions h.finish (spin_hit hU h.second)) ht hw

end Rank2.Expose

