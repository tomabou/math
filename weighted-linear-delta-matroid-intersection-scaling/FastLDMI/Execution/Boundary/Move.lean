import FastLDMI.Execution.Boundary.Page

/-! # Executing the addition and bank selection on a dual change -/

open LDMI
namespace FastLDMI.Boundary
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry
noncomputable section

set_option synthInstance.maxSize 2400
set_option maxRecDepth 3600
set_option maxHeartbeats 280000

variable {A B C K : Type} {m i : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
variable {p : Bank m i K}
variable [Field K] [DecidableEq K]
open Script
variable (p)

def sumPrices (b d : T → ℤ) : Script p (T → ℤ) :=
  table p.cfg.left fun j => do
    let x ← get b j
    let y ← get d j
    add x y

def moveMemory (x : Archive m i K) (d : T → ℤ) (u : Arbor.Store V K) (keep : Bool) :
    Script p (Archive m i K) := do
  let l ← slot x.active
  let b ← slot x.price
  let marks ← slot x.marks
  let s ← slot x.snap
  let y ← slot s.saved
  let z ← choose keep (fun _ => slot s.bank) (fun _ => build .empty)
  let f ← build (Install.Snapshot.mk y z u)
  let q ← sumPrices p b d
  build (Memory.mk l q marks f)

def move (r : Raw.Page m i K) (d : T → ℤ) (keep : Bool)
    (j : Moved T I K W) : Script p (Raw.Page m i K) := do
  let u ← Script.left j
  let g ← Script.right j
  let x ← moveMemory p r.mem d u keep
  commit p {r with mem := x,grid := g}

theorem sumPrices_eq (b d : T → ℤ) :
    Same (sumPrices p b d) (addPrice p.cfg.left b d) := by
  unfold sumPrices addPrice
  apply Same.table
  intro
  refine Same.seq (Same.get _ _) fun _ => ?_
  refine Same.seq (Same.get _ _) fun _ => ?_
  exact Same.add _ _

theorem moveMemory_eq (x : Archive m i K) (d : T → ℤ) (u : Arbor.Store V K) (keep : Bool) :
    Same (moveMemory p x d u keep) (moveMem p.cfg.left x d u keep) := by
  unfold moveMemory moveMem
  iterate 5
    refine Same.seq (Same.slot _) fun _ => ?_
  apply Same.seq
  · apply Same.branch
    · exact Same.slot _
    · exact Same.build _
  intro
  refine Same.seq (Same.build _) fun _ => ?_
  refine Same.seq (sumPrices_eq _ _ _) fun _ => ?_
  exact Same.build _

theorem move_eq (r : Raw.Page m i K) (d : T → ℤ) (keep : Bool) (j : Moved T I K W) :
    Same (move p r d keep j) (writeMove p.cfg.left r d keep j) := by
  unfold move writeMove
  refine Same.seq (Same.left _) fun _ => ?_
  refine Same.seq (Same.right _) fun _ => ?_
  refine Same.seq (moveMemory_eq _ _ _ _ _) fun _ => ?_
  exact commit_eq _ _

end
end FastLDMI.Boundary
