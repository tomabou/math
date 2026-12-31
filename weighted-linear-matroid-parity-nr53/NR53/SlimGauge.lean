import NR53.SlimGroups
import NR53.Journey

/-! The row partition is preserved by a dictionary event. Every terminal part needing selectors contains a row. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Stages Wedge
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} 
  {x x' : Packet F} {a : Desk F} {P : H → FamilyOut F (Fin n)} {i j : Fin n}
  {y : Drive F} {z : MapData F} {A : (startHubs R y).Resolution}
  {g : Guide A} {t : ℕ}

variable {v : Fin n → F} {r u : ℤ}
variable {f : Fin n → Prop} {m : Fin n → Fin n}

def sparse (R : Hubs D H) (x : Data F) := Slim R (side (small n x.1.2))

theorem Inspection.sparse (w : Inspection R y) (s : Front.sparse R y.1.1) :
    Front.sparse w.parts (later y).1.1 := by
  have t : Slim (startHubs R y) (side (small n (litData y).1.2)) := s
  exact t.next w.guide w.root.lit.color D.c D.form

end NR53.Front
