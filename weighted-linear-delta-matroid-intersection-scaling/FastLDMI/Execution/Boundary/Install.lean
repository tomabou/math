import FastLDMI.Execution.Boundary.Renew

/-! # Constructing the two output tables of a panel search -/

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

def remaining (u t : Finset T) : Script p (Finset T) :=
  mask p.cfg.left fun j => do
    let z ← bit t j
    choose z (fun _ => truth false) (fun _ => bit u j)

def prices (b : T → ℤ) (t : Finset T) : Script p (T → ℤ) :=
  table p.cfg.left fun j => do
    let z ← bit t j
    choose z (fun _ => zero) (fun _ => get b j)

def install (x : Archive m i K) (j : Finset T × Install.Snapshot T I K) :
    Script p (Archive m i K) := do
  let t ← Script.left j
  let f ← Script.right j
  let u ← slot x.active
  let b ← slot x.price
  let m' ← slot x.marks
  let l ← remaining p u t
  let v ← prices p b t
  build (Memory.mk l v m' f)

theorem remaining_eq (u t : Finset T) :
    Same (remaining p u t) (Tier.Panel.remaining p.cfg.left u t) := by
  unfold remaining Tier.Panel.remaining
  apply Same.mask
  intro
  refine Same.seq (Same.bit _ _) fun _ => ?_
  apply Same.branch
  · exact ⟨rfl,rfl⟩
  · exact Same.bit _ _

theorem prices_eq (b : T → ℤ) (t : Finset T) :
    Same (prices p b t) (subtractPrice p.cfg.left b t) := by
  unfold prices subtractPrice
  apply Same.table
  intro
  refine Same.seq (Same.bit _ _) fun _ => ?_
  apply Same.branch
  · exact ⟨rfl,rfl⟩
  · exact Same.get _ _

theorem install_eq (x : Archive m i K) (j : Finset T × Install.Snapshot T I K) :
    Same (install p x j) (Tier.Panel.install p.cfg.left x j) := by
  unfold install Tier.Panel.install
  refine Same.seq (Same.left _) fun _ => ?_
  refine Same.seq (Same.right _) fun _ => ?_
  refine Same.seq (Same.slot _) fun _ => ?_
  refine Same.seq (Same.slot _) fun _ => ?_
  refine Same.seq (Same.slot _) fun _ => ?_
  refine Same.seq (remaining_eq _ _ _) fun _ => ?_
  refine Same.seq (prices_eq _ _ _) fun _ => ?_
  exact Same.build _

end
end FastLDMI.Boundary
