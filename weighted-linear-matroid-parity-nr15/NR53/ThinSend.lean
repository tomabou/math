import NR53.ThinShift

/-! The live-mask signal for the shifted trial alters no dimension or address. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Forest
open Finset Phase Locations Graph
variable {F : Type} [Field F] [DecidableEq F] {m p n : ℕ} {A : Mat F m p}
  {t : TreeData} {G : Locations m t.1 (count t+1)}
  {S : Selection m} {J K : Selection p} {w : Mem Bool} {a : Mem ℤ}
variable {M : ℕ} {f : Fin (count t+1) → ℕ} {key : Depot F}
variable (b : ForSet m t S G) (v : ∀ i : Fin m, w i.val = true ↔ i ∈ S)
include b v
local notation "X" => request m p a t w
local notation "D" => readTree m t
local notation "W" => fun i : Fin p => a (Fin.val i)
local notation "Y" => planTo X M

local notation "Z" => ((X,key) : Job F)
variable (u : Ready A (fun i => a i.val) J S (readTree m t) key)
  (h : Feasible A (fun i => a i.val) (readTree m t) J S)
  (lim : G.Maxima A (fun i => a i.val) (readTree m t) J S f)
include u h lim

theorem light_send (e : Light S key) : Light S (send Z).2.1 := by
  have q : Light S (prepare Z) := e
  exact q.moved (prepared b v u h lim)

end NR53.Branched
