import NR53.BranchedCap
import NR53.BranchedState

/-! The rectangular gate queries and detection of violations are charged to their actual stack search. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched

/-! A common-width test from any ready state. This uses the stored stacks even during the intermediate infeasible tests. -/
section
open Forest
open Finset Phase Locations Graph
variable {F : Type} [Field F] [DecidableEq F] {m p n : ℕ} {A : Mat F m p}
  {t : TreeData} {G : Locations m t.1 (count t+1)}
  {S : Selection m} {J K : Selection p} {w : Mem Bool} {a : Mem ℤ}
variable {M : ℕ} {f : Fin (count t+1) → ℕ} {key : Depot F}

abbrev Job (F : Type) := Request × Depot F

def plain (z : Job F) : CommonJob F := (z.1,z.2.1)

def supplied (r : Request) (z : Depot F) (y : Plan) :=
  increase z r.1.1 r.2.2.2 (uplift r.1.1 y)

variable (b : ForSet m t S G) (v : ∀ i : Fin m, w i.val = true ↔ i ∈ S)
include b v
local notation "X" => request m p a t w
local notation "D" => readTree m t
local notation "W" => fun i : Fin p => a (Fin.val i)
local notation "Y" => planTo X M

end

end NR53.Branched
