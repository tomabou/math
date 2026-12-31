import NR53.GateFamily
import NR53.UseBudget

/-! Carry the tagged families, disjoint ID blocks and original prices along an actual inspection. Every returned support can be used at the previous state. -/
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

open Wedge.Recover
variable {L : Type} [DecidableEq L] {Q : H → Tagged F (Fin n) L}
  {bits : H → Set L} {pay : L → ℤ} {Z : Finset (Fin n)} {J : Finset L}

namespace Inspection
variable (w : Inspection R y)

def names (Q : H → Tagged F (Fin n) L) := w.guide.stated D.form Q

end Inspection

namespace Gated
variable (b : Gated R y (fun i => forget (Q i)) f m) (w : Inspection R y)
include b w

end Gated

end NR53.Front
