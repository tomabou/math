import NR53.Preset
import NR53.BisectCost

/-! The gate search at the end of a move is a genuine decision
oracle for the support of one tight augmentation. -/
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
variable {b : ℕ} [DecidableEq F] [Fintype H]

section

namespace SignedChart
variable (h : SignedChart A e w (shift L M) R place g x) (v : Feasible A w L J S)
include h v

end SignedChart

end

/-! At the endpoint the result is either an exhaustion certificate
or an actual exchange mask on the original names. -/
section

abbrev PointJob (F : Type) := PricedData F × ℕ × ℕ

namespace SignedChart
variable (h : SignedChart A e w (shift L M) R place g x) (v : Feasible A w L J S)
include h v

end SignedChart

end

end NR53.Ordinary
