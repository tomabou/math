import NR53.HitNames
import NR53.HISemantics

/-! The two compressed paths together have exactly twice the distance
many stored endpoints. Their two heads identify all lost unit columns. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
open Finset UMP.Dictionary UMP.HI.Reverse
variable {r p N j k : ℕ} {J : Selection p} {S : Selection r}
open UMP.HI.Config
variable {F : Type} [Field F] [DecidableEq F] {A : Mat F r p}
  {t : UMP.HI.State (Vertex p r (N+1)) F} {x y : Vertex p r (N+1)}

theorem hit_facts {B : UMP.Stored.Packed F J S} (h : UMP.Augment.Completed A J S)
    (ok : UMP.Stored.unpack B = fundamental h) (bound : 2*p ≤ N)
    (hit : (schedule B N k).1 = .hit t j x y) :
    Roots (t.path x) ∧ Roots (t.path y) ∧
    distance J (project J t x y) = 2*j+1 ∧ 2*j+1 ≤ r ∧
    (stored J S (t.path x)).2.1 + (stored J S (t.path y)).2.1 = 2*(2*j+1) := by
  have sl := (UMP.HI.Carry.schedule_hit h ok bound hit).1
  have short : distance J (project J t x y) + 1 ≤ r :=
    UMP.Gain.le_rank h.independent sl.1
  rw [schedule_normal h ok] at hit
  have hs := (Coord.independent h J).mpr h.independent
  have e : distance J (project J t x y) = 2*j+1 := (hit_shape hs bound hit).2
  have o := outer_data hs bound hit
  obtain ⟨ctx,lx,ly,_⟩ := hit_data hs bound hit
  obtain ⟨_,log⟩ := hit_log hs bound hit
  obtain ⟨_,tr⟩ := ctx.1.2.2.2
  have cens := (setup_bank bound).census tr
  have part {v} := path_singleton (x := v) cens o.forest o.orig o.core log
  obtain ⟨i,_,ex,mx⟩ := part lx
  obtain ⟨l,_,ey,my⟩ := part ly
  refine ⟨⟨i,ex,mx⟩,⟨l,ey,my⟩,e,by omega,?_⟩
  rw [Coord.active h] at o
  have ax := o.core.mass _ o.lx
  have ay := o.core.mass _ o.ly
  unfold stored
  rw [strand_length,strand_length,ax,ay,← Nat.left_distrib,o.sum]

end NR53.Ordinary.HI
