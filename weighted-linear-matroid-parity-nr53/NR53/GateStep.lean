import NR53.ClockInvariant
import NR53.NoFusion
import NR53.RootQuery

/-! A prescribed feasible endpoint gives a global lower bound on every
two-gate fee. At every strictly earlier scan this rules out interference
between the temporary singletons and all other parts. -/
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

section

def targetPrice (y : Drive F) : ℤ := 2*((y.2.2.1:ℤ)-y.2.1)

structure Gated (R : Hubs D H) (y : Drive F) (P : H → FamilyOut F (Fin n))
    (f : Fin n → Prop) (m : Fin n → Fin n) : Prop where
  sound : Sound R y P
  gates : AllGates D f
  head : ∀ i, f i → R.hub (R.ofAxis i) = i
  single : ∀ i, f i → SingleGate R (R.ofAxis i) (m i)
  free : ∀ i : Fin n, f i → y.2.1 + y.1.2 i = 0
  bound : ∀ i, f i → ∀ v, fees R P (axis F i) v → targetPrice y ≤ v

namespace Gated
variable (b : Gated R y P f m)
include b

end Gated

end

/-! Every temporary part keeps its two coordinates, with opposite
velocities. This is a statement about the computed decomposition. -/
namespace Gated
variable (b : Gated R y P f m) (w : Inspection R y)

end Gated

end NR53.Front
