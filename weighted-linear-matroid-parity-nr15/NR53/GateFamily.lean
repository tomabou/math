import NR53.GateStep
import NR53.RootSets

/-! The same gate run preserves the fee of *every* prescribed
subset of actual singletons, not only trials of size two. -/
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
variable {Z : Finset (Fin n)}

def others (R : Hubs D H) (f : Fin n → Prop) := {k | ¬ f (R.hub k)}
def Mates (f : Fin n → Prop) (m : Fin n → Fin n) (Z : Finset (Fin n)) :=
  ∀ i ∈ Z, ∃ j, f j ∧ m j = i

def owed (y : Drive F) (Z : Finset (Fin n)) : ℤ :=
  -∑ i ∈ Z, (evalAt n y.1.2 i - ↑y.2.2.1)

def enables (R : Hubs D H) (y : Drive F) (P : H → FamilyOut F (Fin n))
    (f : Fin n → Prop) (Z : Finset (Fin n)) :=
  payable P (others R f) (matrixForm D.form) Z (owed y Z)

namespace Gated
variable (b : Gated R y P f m) (w : Inspection R y)
include b

end Gated

end

/-! One terminal graph represents all attainable residual unit
sets. Its data, partition, and positions are shared by all queries. -/
section

def acceptsSet (R : Hubs D H) (f : Fin n → Prop) (Z : Finset (Fin n)) :=
  ∃ x, Mix (virtuals R) (others R f) x ∧ testAxes (matrixForm D.form) Z x ≠ 0

structure EndGraph (R : Hubs D H) (x : Data F) (f : Fin n → Prop) (m : Fin n → Fin n) :
    Prop where
  view : InputOK R x
  gates : AllGates D f
  head : ∀ i, f i → R.hub (R.ofAxis i) = i
  single : ∀ i, f i → SingleGate R (R.ofAxis i) (m i)

namespace Gated
variable (b : Gated R y P f m)
include b

end Gated

end

end NR53.Front
