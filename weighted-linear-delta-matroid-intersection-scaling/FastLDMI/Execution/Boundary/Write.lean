import FastLDMI.Execution.Boundary.Move

/-! # Answer, report and upper-stage writebacks, including the selected cache update -/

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

def answer (r : Raw.Page m i K) (w : W → ℕ) : Script p (Raw.Page m i K) := do
  let y ← present w
  commit p {r with scratch := y}

def report (r : Raw.Page m i K) (g : Packet T I K) : Script p (Raw.Page m i K) := do
  let x ← Script.left g
  let e ← Script.right g
  let y ← present e
  commit p {r with mem := x,extra := y}

def lift (r : Raw.Page m i K) (d : T → ℤ)
    (e : Extra T I K) (j : Moved T I K W × Square T I K) : Script p (Raw.Page m i K) := do
  let h ← Script.left j
  let a ← Script.right j
  let u ← Script.left h
  let g ← Script.right h
  let x ← moveMemory p r.mem d u false
  let b ← slot r.mem
  let l ← slot b.active
  let w ← Script.right e
  let z ← Script.left e
  let m' ← Script.right z
  let c ← invoke (.update l u w)
  let v ← pair a m'
  let y ← pair v c
  let t ← present y
  commit p {r with mem := x,grid := g,extra := t}

theorem answer_eq (r : Raw.Page m i K) (w : W → ℕ) :
    Same (answer p r w) (writeAnswer r w) := by
  unfold answer writeAnswer
  refine Same.seq (Same.present _) fun _ => ?_
  exact commit_eq _ _

theorem report_eq (r : Raw.Page m i K) (g : Packet T I K) :
    Same (report p r g) (writeReport r g) := by
  unfold report writeReport
  refine Same.seq (Same.left _) fun _ => ?_
  refine Same.seq (Same.right _) fun _ => ?_
  refine Same.seq (Same.present _) fun _ => ?_
  exact commit_eq _ _

theorem lift_eq (r : Raw.Page m i K) (d : T → ℤ) (e : Extra T I K)
    (j : Moved T I K W × Square T I K) :
    Same (lift p r d e j) (writeLift p.cfg.left r d p.high e j) := by
  unfold lift writeLift
  refine Same.seq (Same.left _) fun _ => ?_
  refine Same.seq (Same.right _) fun _ => ?_
  refine Same.seq (Same.left _) fun _ => ?_
  refine Same.seq (Same.right _) fun _ => ?_
  refine Same.seq (moveMemory_eq _ _ _ _ _) fun _ => ?_
  refine Same.seq (Same.slot _) fun _ => ?_
  refine Same.seq (Same.slot _) fun _ => ?_
  refine Same.seq (Same.right _) fun _ => ?_
  refine Same.seq (Same.left _) fun _ => ?_
  refine Same.seq (Same.right _) fun _ => ?_
  refine Same.seq (Same.invoke (.update _ _ _)) fun _ => ?_
  refine Same.seq (Same.pair _ _) fun _ => ?_
  refine Same.seq (Same.pair _ _) fun _ => ?_
  refine Same.seq (Same.present _) fun _ => ?_
  exact commit_eq _ _

end
end FastLDMI.Boundary
