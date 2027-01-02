import NR53.LedgerCore

/-! After a numerical motion all pages, charts, masks and signed leaf costs refer to the same physical history. -/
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

open Ordinary Packing
variable {l : Answer} {c : Addr} {x : Tableau F} {d₀ : IndexStack F}
variable (g : Documented A (fun i => a i.val) (readTree m t) J S l (key,x,c) d₀)
  (h : Feasible A (fun i => a i.val) (readTree m t) J S)
  (lim : G.Maxima A (fun i => a i.val) (readTree m t) J S f)
include g h lim
local notation "E" => readTree m (tree Z)

abbrev CarryIn (F : Type) := MoveIn F × IndexStack F
abbrev CarryOut (F : Type) := MoveOut F × IndexStack F

def transport (a : CarryIn F) : CarryOut F :=
  (move a.1,track (prepare a.1.1) (extent a.1.1) a.2)

local notation "O" => transport ((Z,x,c,l),d₀)

end NR53.Branched
