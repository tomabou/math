import FastLDMI.Execution.Boundary.Page

/-! # Reading, resetting and repricing marks one slot at a time -/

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

def renew (c : I → Scaling.Mark) : Script p (I → Scaling.Mark) :=
  table p.cfg.right fun j => do
    let v ← get c j
    let z ← slot v.z
    build (Scaling.Mark.mk z none)

def weights (a : I → ℤ) (c : I → Scaling.Mark) : Script p (I → ℤ) :=
  table p.cfg.right fun j => do
    let v ← get c j
    let z ← slot v.z
    let y ← get a j
    let b ← sub y z
    let u ← add b b
    add u u

def reset (x : Archive m i K) : Script p (Archive m i K) := do
  let l ← slot x.active
  let b ← slot x.price
  let h ← slot x.marks
  let f ← slot x.snap
  let y ← renew p h
  build (Memory.mk l b y f)

theorem renew_eq (c : I → Scaling.Mark) : Same (renew p c) (Flux.renew p.cfg.right c) := by
  unfold renew Flux.renew
  apply Same.table
  intro
  refine Same.seq (Same.get _ _) fun _ => ?_
  refine Same.seq (Same.slot _) fun _ => ?_
  exact Same.build _

theorem weights_eq (a : I → ℤ) (c : I → Scaling.Mark) :
    Same (weights p a c) (Flux.weights p.cfg.right a c) := by
  unfold weights Flux.weights
  apply Same.table
  intro
  refine Same.seq (Same.get _ _) fun _ => ?_
  refine Same.seq (Same.slot _) fun _ => ?_
  refine Same.seq (Same.get _ _) fun _ => ?_
  refine Same.seq (Same.sub _ _) fun _ => ?_
  refine Same.seq (Same.add _ _) fun _ => ?_
  exact Same.add _ _

theorem reset_eq (x : Archive m i K) :
    Same (reset p x) (Tier.Panel.reset p.cfg.right x) := by
  unfold reset Tier.Panel.reset
  iterate 4
    refine Same.seq (Same.slot _) fun _ => ?_
  refine Same.seq (renew_eq _ _) fun _ => ?_
  exact Same.build _

end
end FastLDMI.Boundary
