import NR53.WeaveBest

/-! Size of a best feasible exchange subject to a mask.
The consumer of this interface never receives a minimizing witness. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Matrix Module Skew
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {e : LocalAxes J S ≃ Fin r}
open Wedge Skew.Hubs
variable {e₀ : ℕ} {L : Prices r e₀} {w : Fin p → ℤ} {Q : Finset (Name p S)}

open Front
variable {n : ℕ} {D : Family F (Fin n) (Name p S)} {H : Type}
  {R : Hubs D H} {x : PricedData F} {g : Fin n → Prop}
  {place : End p S → Fin n}
variable {M : ℕ} {d : Mem ℕ}
variable {m : Fin n → Fin n} {i : Fin n}

variable {b : ℕ} {Y : Finset (Name p S)}

namespace Physical
variable (a : Physical A e R place g)
include a

end Physical

def realRows (R : Hubs D H) (x : PricedData F) :=
  ∀ j : ↥S, (R.tip (.inr j)).val < x.1.1.2

variable [DecidableEq F] [Fintype H]

namespace SignedChart
variable (a : SignedChart A e w (shift L M) R place g x) (v : Feasible A w L J S)
  (y : realRows R x)
include a v y

end SignedChart
end NR53.Ordinary
