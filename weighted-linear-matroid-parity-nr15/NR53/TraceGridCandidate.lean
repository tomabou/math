import NR53.TraceGridBox
import NR53.TraceGridRead
import NR53.RecallSaveCost

/-! The two scalar edge probes of one insertion test use the very same lazy plate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Recall
open Finset Matrix Skew Skew.Hubs Skew.Hubs.Delayed Skew.Hubs.Guide Classical
variable {F X : Type} [Field F] [DecidableEq F] {J : Type*} {T : J → ℝ}
  {n m k i j s t l : ℕ}
open Front
variable {c : X → Config F} {r : X → RankMap} {j₀ i₀ : X → ℕ}
  {x : J → X} {C : J → Config F} {A : J → RankMap}
variable {Z : J → Office F} {P : J → Mem ℕ} {B : J → Mem Label}
  {N : J → ℕ}
open Scope Panel
variable {V : J → Scope.Plate F} {L : J → ℕ} {D : J → ℕ}

def patchConfig (c : Config F) (g : Grid F) : Config F :=
  ((putGrid c.1.1 g,c.1.2),c.2)

def cutConfig (c : Config F) := patchConfig c (fun _ _ => 0)

/-! The width-sensitive cost is precisely proportional to insertion work, excluding the per-index setup. -/
def gridTableWork (c : Config F) (a : RankMap) (r : ℕ) :=
  ∑ j ∈ range c.2.2.1, (width c a j*(r+1)+1)

end NR53.Reserve.Recall
