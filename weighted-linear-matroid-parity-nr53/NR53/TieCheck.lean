import NR53.SignedCost
import NR53.TrimCost

/-! W.5 when the active dictionary has only ordinary pairs.
For every input table satisfying the entrywise invariant, one
linear scan tests exhaustion of all positive-consumption ties. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Matrix Module Skew
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {e : LocalAxes J S ≃ Fin r}
open Wedge
variable {e₀ : ℕ} {L : Prices r e₀} {w : Fin p → ℤ} {Q : Finset (Name p S)}

open Front
variable {n : ℕ} {D : Family F (Fin n) (Name p S)} {H : Type}
  {R : Hubs D H} {x : PricedData F} {g : Fin n → Prop}
  {place : End p S → Fin n}

structure SignedChart (A : Mat F r p) (e : LocalAxes J S ≃ Fin r)
    (w : Fin p → ℤ) (L : Prices r e₀) (R : Hubs D H)
    (place : End p S → Fin n) (g : Fin n → Prop) (x : PricedData F) : Prop
    extends Physical A e R place g where
  layout : InputOK R x.1
  nonneg : Covers D x.2
  zero : QuietAt D x.2
  price : pairPrice R (evalAt n x.2) = charge J S w L

namespace SignedChart
variable (a : SignedChart A e w L R place g x)
include a

variable [DecidableEq F] [Fintype H]

end SignedChart

variable [DecidableEq F]

end NR53.Ordinary
