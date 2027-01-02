import NR53.SparseRankReserve

/-! Canonical representative data can be reconstructed from the four fields of a reading, including non-hub rows. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x : Data F} {a : Desk F} {i j : Fin n} {z : MapData F} {k : H}
open scoped Classical
open EchoCheck

def cardOf (hot : Bool) (speed : ℤ) (hub i : ℕ) : Card F :=
  ((if hot then hub else i,if speed = 0 then 0 else 1,hot),0,0,0)

namespace Shows
variable (s : Shows z g) (d : InputOK R z.1)
include s d

theorem storage_card (i : Fin n) :
    pinCard z (votes z) i.val =
    cardOf (wideAt (reselect z) i.val) (rateAt (reselect z) i.val)
      (markAt (reselect z) i.val) i.val := by
  have h := s.show_new d
  simp only [cardOf,pinCard,h.pin,h.speed,s.speed,g.waits,(s.picked d).waits,s.pin]
  rw [show wideAt (reselect z) i.val = wideAt z i.val from
    Bool.eq_iff_iff.mpr ((h.full i).trans (s.full i).symm)]
  by_cases t : E.full (R.ofAxis i)
  · rw [ite_eq_left ((s.full _).mpr t),ite_eq_left ((s.full _).mpr t)]
    simp only [Guide.point,picked,ite_eq_left t,s.rep_val d _ t]
  · simp only [ite_eq_right (mt (s.full _).mp t)]

end Shows

end NR53.Front
