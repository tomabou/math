import FastLDMI.Execution.Boundary.Memory

/-! # One digit's boot code with both matrix and distance initialization -/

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

def boot (h : 0 < m) (q : CallTree.Launch m i K) : Script p (Raw.Page m i K) := do
  let s ← Script.left q
  let payment ← Script.right q
  let l ← Script.left payment
  let c ← Script.right payment
  let a ← slot s.mat
  let b ← slot s.prices
  let t ← pair (Matrix.of a) b
  let u ← invoke (.mount t)
  let d ← invoke (.grid s (Global.terminal h i))
  let x ← fill p s l u
  let y ← decode p l c
  commit p (Runtime.mk a y d x none none none)

theorem boot_eq (h : 0 < m) (q : CallTree.Launch m i K) :
    Same (boot p h q) (Global.boot (Tier.Emit.ordinal m) p.cfg (Global.terminal h i) q) := by
  unfold boot Global.boot
  refine Same.seq (Same.left _) fun _ => ?_
  refine Same.seq (Same.right _) fun _ => ?_
  refine Same.seq (Same.left _) fun _ => ?_
  refine Same.seq (Same.right _) fun _ => ?_
  refine Same.seq (Same.slot _) fun _ => ?_
  refine Same.seq (Same.slot _) fun _ => ?_
  refine Same.seq (Same.pair _ _) fun _ => ?_
  refine Same.seq (Same.invoke (.mount _)) fun _ => ?_
  refine Same.seq (Same.invoke (.grid _ _)) fun _ => ?_
  refine Same.seq (fill_eq _ _ _ _) fun _ => ?_
  refine Same.seq (decode_eq _ _ _) fun _ => ?_
  exact commit_eq _ _

end
end FastLDMI.Boundary
