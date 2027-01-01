import FastLDMI.Execution.Boundary.Page

/-! # Preparing the numerical tree and query arguments -/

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

def scene (b : Numeric.Tree T W) (r : Raw.Page m i K) (s : Finset W) :
    Script p (Scene T I K W) := do
  let t ← slot b
  let g ← slot r.grid
  let x ← slot r.mem
  let a ← slot r.digits
  let q ← slot s
  build (Scene.mk t g x a q)

def ask {J : Type} (b : Numeric.Tree T W) (r : Raw.Page m i K) (s : Finset W) (f : W → J) :
    Script p (Scene T I K W × (W → J)) := do
  let t ← scene p b r s
  pair t f

def high (b : Numeric.Tree T W) (r : Raw.Page m i K) (s : Finset W)
    (e : Extra T I K) (f : W → ℕ) : Script p (Scene T I K W × Square T I K × (W → ℕ)) := do
  let z ← Script.left e
  let g ← Script.left z
  let t ← scene p b r s
  let y ← pair g f
  pair t y

def size (b : Numeric.Tree T W) (r : Raw.Page m i K) :
    Script p (Numeric.Tree T W × Distance.MatrixD V W × Finset T) := do
  let x ← slot r.mem
  let s ← slot x.active
  let y ← pair r.grid s
  pair b y

theorem scene_eq (b : Numeric.Tree T W) (r : Raw.Page m i K) (s : Finset W) :
    Same (scene p b r s) (readScene b r s) := by
  unfold scene readScene
  iterate 5
    apply Same.seq
    · exact Same.slot _
    intro
  exact Same.build _

theorem ask_eq {J : Type} (b : Numeric.Tree T W) (r : Raw.Page m i K) (s : Finset W)
    (f : W → J) : Same (ask p b r s f) (askInput b r s f) := by
  unfold ask askInput
  apply Same.seq
  · exact scene_eq _ _ _ _
  intro
  exact Same.pair _ _

theorem high_eq (b : Numeric.Tree T W) (r : Raw.Page m i K) (s : Finset W)
    (e : Extra T I K) (f : W → ℕ) :
    Same (high p b r s e f) (highInput b r s e f) := by
  unfold high highInput
  iterate 2
    apply Same.seq
    · exact Same.left _
    intro
  apply Same.seq
  · exact scene_eq _ _ _ _
  intro
  apply Same.seq
  · exact Same.pair _ _
  intro
  exact Same.pair _ _

theorem size_eq (b : Numeric.Tree T W) (r : Raw.Page m i K) :
    Same (size p b r) (sizeInput b r) := by
  unfold size sizeInput
  iterate 2
    apply Same.seq
    · exact Same.slot _
    intro
  apply Same.seq
  · exact Same.pair _ _
  intro
  exact Same.pair _ _

end
end FastLDMI.Boundary
