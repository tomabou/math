import FastLDMI.Tier.Batch.Seal

/-!
# Joining banks on disjoint groups

The component containing a destination axis determines which snapshot
supplies the entry there. A read of an absent snapshot uses its empty
entry. The descendants themselves are only referenced.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Batch
open Polar Bundle Arbor Polar.Frontier Pulse
noncomputable section

variable {V K : Type} [Field K] [DecidableEq V] {h i j : V}


variable {x : Deck V K} {v : Frame V K} {F : Draft V K}
  {Y : Bin V K} {q : V → ℤ} {f : V → K} {l : ℤ}
  {b : Bed V K} {c : V → Twig V K} {P P₀ P₁ : Book V K}
  {M N A O : Polar.Change V K} {w : Disk V K}


variable {Z : Bin V K}

def pick (x : Deck V K) (Y : Bin V K) (i : V) : Pulse (Bin V K) := do
  let g ← ref x.group
  let h ← read g i
  let R ← ref x.roots
  let b ← bit R h
  test b (fun _ => ref Y) fun _ => do
    let p ← ref x.bins
    read p h


def copyOwner (Y : Bin V K) (i : V) : Pulse (Option V) := do
  let y ← ref Y
  match y with
  | .empty => ref none
  | .record p _ _ =>
    let q ← ref p
    read q i

def copyRead (Y : Bin V K) (i : V) : Pulse (Option (Disk V K)) := do
  let y ← ref Y
  match y with
  | .empty => ref none
  | .record _ r _ =>
    let q ← ref r
    read q i

def copyUnder (Y : Bin V K) (i : V) : Pulse (Bin V K) := do
  let y ← ref Y
  match y with
  | .empty => ref .empty
  | .record _ _ u =>
    let q ← ref u
    read q i

def switchCell {A : Type} (x : Deck V K) (Y : Bin V K)
    (get : Bin V K → V → Pulse A) (i : V) : Pulse A := do
  let z ← pick x Y i
  get z i

def mix (d : Axis V) (x : Deck V K) (Y : Bin V K) : Pulse (Bin V K) := do
  let p ← tab d (switchCell x Y copyOwner)
  let r ← tab d (switchCell x Y copyRead)
  let u ← tab d (switchCell x Y copyUnder)
  let p' ← ref p
  let r' ← ref r
  let u' ← ref u
  ref (Bin.record p' r' u')

def SameBank (C : V → Prop) (Y Z : Bin V K) : Prop :=
  ∀ i, C i → Z.owner i = Y.owner i ∧ Z.read i = Y.read i ∧ Z.under i = Y.under i

section
omit [Field K]

theorem pick_time (x : Deck V K) (Y : Bin V K) (i : V) :
    (pick x Y i).time ≤ 24 := by
  simp only [pick,bind_time,ref_time,test_time,Pulse.read,bit]
  split <;> decide

theorem pick_val (x : Deck V K) (Y : Bin V K) (i : V) :
    (pick x Y i).val = if x.group i ∈ x.roots then Y else x.bins (x.group i) := by
  simp [pick,test_val,bit,Pulse.read]

omit [DecidableEq V] in
theorem copyOwner_time (Y : Bin V K) (i : V) :
    (copyOwner Y i).time ≤ 16 := by
  cases Y <;> simp [copyOwner,Pulse.read]

omit [DecidableEq V] in
theorem copyRead_time (Y : Bin V K) (i : V) :
    (copyRead Y i).time ≤ 16 := by
  cases Y <;> simp [copyRead,Pulse.read]

omit [DecidableEq V] in
theorem copyUnder_time (Y : Bin V K) (i : V) :
    (copyUnder Y i).time ≤ 16 := by
  cases Y <;> simp [copyUnder,Pulse.read]

theorem switchCell_time {A : Type} (x : Deck V K) (Y : Bin V K)
    {get : Bin V K → V → Pulse A}
    (b : ∀ z i, (get z i).time ≤ 16) (i : V) :
    (switchCell x Y get i).time ≤ 41 := by
  have c := b (pick x Y i).val i
  have u := pick_time x Y i
  rw [switchCell,bind_time]
  omega

theorem mix_time (d : Axis V) (x : Deck V K) (Y : Bin V K) :
    (mix d x Y).time ≤ 160*(d.len+1) := by
  have p := tab_le d (switchCell_time x Y (get:=copyOwner) copyOwner_time)
  have r := tab_le d (switchCell_time x Y (get:=copyRead) copyRead_time)
  have u := tab_le d (switchCell_time x Y (get:=copyUnder) copyUnder_time)
  simp only [mix,bind_time,ref_time]
  omega

theorem mix_match (d : Axis V) (x : Deck V K) (Y : Bin V K) (h : V) :
    SameBank (x.part h) (if h ∈ x.roots then Y else x.bins h) (mix d x Y).val := by
  intro i p
  change
    (switchCell x Y copyOwner i).val = _ ∧ (switchCell x Y copyRead i).val = _ ∧
      (switchCell x Y copyUnder i).val = _
  simp only [switchCell,bind_val,pick_val,show x.group i = h from p]
  cases (if h ∈ x.roots then Y else x.bins h) <;> exact ⟨rfl,rfl,rfl⟩
end

end
end FastLDMI.Tier.Batch
