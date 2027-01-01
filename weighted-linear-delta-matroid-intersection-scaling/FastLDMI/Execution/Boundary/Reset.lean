import FastLDMI.Execution.Boundary.Page

/-! # Rebuild arguments and all field stores of both reset branches -/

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

def blank (x : Archive m i K) : Script p (Archive m i K) := do
  let l ← slot x.active
  let b ← slot x.price
  let m' ← slot x.marks
  let t ← slot x.snap
  let y ← slot t.saved
  let q ← build (Tier.Bin.empty : Tier.Bin V K)
  let u ← slot t.tree
  let f ← build (Install.Snapshot.mk y q u)
  build (Memory.mk l b m' f)

def prepareBuild (x : Archive m i K) (Z : Mat V K) :
    Script p (Arbor.Store V K × Mat V K) := do
  let s ← slot x.snap
  let t ← slot s.tree
  pair t Z

def start (r : Raw.Page m i K) (z : Zone) (x : Archive m i K) :
    Script p (Raw.Page m i K) := do
  let b ← present z
  commit p {r with mem := x,phase := b}

def upper (r : Raw.Page m i K) (z : Zone) (x : Archive m i K) (Z : Mat V K)
    (j : Square T I K × Cargo T I K) : Script p (Raw.Page m i K) := do
  let g ← Script.left j
  let c ← Script.right j
  let t ← present z
  let i' ← pair g Z
  let h ← pair i' c
  let e ← present h
  commit p {r with mem := x,phase := t,extra := e}

theorem blank_eq (x : Archive m i K) : Same (blank p x) (blankOut x) := by
  unfold blank blankOut
  iterate 5
    apply Same.seq
    · exact Same.slot _
    intro
  apply Same.seq
  · exact Same.build _
  intro
  apply Same.seq
  · exact Same.slot _
  intro
  apply Same.seq
  · exact Same.build _
  intro
  exact Same.build _

theorem prepareBuild_eq (x : Archive m i K) (Z : Mat V K) :
    Same (prepareBuild p x Z) (buildInput x Z) := by
  unfold prepareBuild buildInput
  apply Same.seq
  · exact Same.slot _
  intro
  apply Same.seq
  · exact Same.slot _
  intro
  exact Same.pair _ _

theorem start_eq (r : Raw.Page m i K) (z : Zone) (x : Archive m i K) :
    Same (start p r z x) (writeStart r z x) := by
  unfold start writeStart
  apply Same.seq
  · exact Same.present _
  intro
  exact commit_eq _ _

theorem upper_eq (r : Raw.Page m i K) (z : Zone) (x : Archive m i K) (Z : Mat V K)
    (j : Square T I K × Cargo T I K) :
    Same (upper p r z x Z j) (writeUpper r z x Z j) := by
  unfold upper writeUpper
  apply Same.seq
  · exact Same.left _
  intro
  apply Same.seq
  · exact Same.right _
  intro
  apply Same.seq
  · exact Same.present _
  intro
  iterate 2
    apply Same.seq
    · exact Same.pair _ _
    intro
  apply Same.seq
  · exact Same.present _
  intro
  exact commit_eq _ _

end
end FastLDMI.Boundary
