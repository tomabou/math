import FastLDMI.Tier.Stream.List

/-! # Directories of immediate children during contact emission -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Stream
open Polar Arbor Traverse Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ} {x y : State V K} {t : Policy} {z : Traverse.View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Entry V K}
  {es : List (Entry V K)}


section
omit [Field K] [Fintype V]

def classify (s : Entry V K) (i : V) : Pulse (Option V) := do
  let w ← ref s.item
  let u ← ref w.scope
  let d ← bit u i
  test d (fun _ => do
    let c ← ref w.low
    let g ← ref c.m
    let h ← read g i
    Batch.putSome h) (fun _ => ref none)

def leader (r : Axis V) (s : Entry V K) (i : V) : Pulse (Option V) := do
  let d ← classify s i
  Pulse.cases d (fun _ => ref none) fun k => do
    let b ← equal r k i
    test b (fun _ => do
      let w ← ref s.item
      let h ← ref w.hub
      Batch.putSome h) (fun _ => ref none)

def members (r : Axis V) (s : Entry V K) := Batch.bucket r (classify s)
def leaders (r : Axis V) (s : Entry V K) := do
  let v ← Batch.bucket r (leader r s)
  let w ← ref s.item
  let h ← ref w.hub
  read v h

abbrev kids (r : Axis V) (s : Entry V K) := (leaders r s).val
abbrev axes (r : Axis V) (s : Entry V K) := (members r s).val

theorem classify_time (s : Entry V K) (i : V) : (classify s i).time ≤ 24 := by
  simp only [classify,bind_time,bit,test_time,ref_time,Pulse.read,Batch.putSome]
  split <;> decide

theorem leader_time (r : Axis V) (s : Entry V K) (i : V) : (leader r s i).time ≤ 48 := by
  have a := classify_time s i
  simp only [leader,bind_time,cases_time,ref_time,equal,test_time,Batch.putSome]
  split <;> first | split <;> omega | omega

theorem members_time (r : Axis V) (s : Entry V K) :
    (members r s).time ≤ 8+r.len*64 := Batch.bucket_time r (classify_time s)

theorem leaders_time (r : Axis V) (s : Entry V K) :
    (leaders r s).time ≤ 16+r.len*88 := by
  have a := Batch.bucket_time r (leader_time r s)
  simp only [leaders,bind_time,ref_time,Pulse.read]; omega

theorem members_nodup (r : Axis V) (s : Entry V K) (h : V) :
    (axes r s h).Nodup := Batch.bucket_nodup ..

theorem leaders_nodup (r : Axis V) (s : Entry V K) :
    (kids r s).Nodup := Batch.bucket_nodup r (leader r s) s.item.hub

theorem classify_val (s : Entry V K) (i : V) :
    (classify s i).val = if i ∈ s.item.scope then some (s.item.low.m i) else none := by
  simp [classify,test_val,bit,Pulse.read,Batch.putSome]

@[simp] theorem mem_axes :
    i ∈ axes r s h ↔ i ∈ s.item.scope ∧ s.item.low.m i = h := by
  rw [axes,members,Batch.mem_bucket,classify_val]
  split <;> simp_all

@[simp] theorem mem_kids : h ∈ kids r s ↔ h ∈ s.item.scope ∧ s.item.low.m h = h := by
  change h ∈ (Batch.bucket r (leader r s)).val s.item.hub ↔ _
  rw [Batch.mem_bucket,leader,bind_val,classify_val]
  split <;> simp_all [cases_val,test_val,equal,Batch.putSome]

def sectionFor (r : Axis V) (s : Entry V K) (i h : V) :=
  if s.item.low.m i = h then [] else axes r s h

def row (r : Axis V) (s : Entry V K) (i : V) :=
  if i ∈ s.item.scope then (kids r s).flatMap (sectionFor r s i) else []

theorem skip (r : Axis V) (s : Entry V K) (i : V) :
    (kids r s).length ≤ 1+((kids r s).flatMap (sectionFor r s i)).length := by
  apply length_flat_le (a:=s.item.low.m i) _ _ (leaders_nodup ..)
  intro j m e
  have t : j ∈ axes r s j := mem_axes.mpr (mem_kids.mp m)
  rw [sectionFor,if_neg (Ne.symm e)]
  exact List.ne_nil_of_mem t

theorem stage_iff (r : Axis V) (s : Entry V K) (i j h : V) :
    j ∈ sectionFor r s i h ↔
      s.item.low.m i ≠ h ∧ j ∈ s.item.scope ∧ s.item.low.m j = h := by
  by_cases u : s.item.low.m i = h <;> simp [sectionFor,u]

theorem row_nodup (r : Axis V) (s : Entry V K) (i : V) :
    (row r s i).Nodup := by
  unfold row
  split
  · rw [List.nodup_flatMap]
    constructor
    · intro h _
      unfold sectionFor
      split
      · exact .nil
      exact members_nodup ..
    apply (leaders_nodup r s).imp
    intro h k e j w g
    exact e (((stage_iff ..).mp w).2.2.symm.trans ((stage_iff ..).mp g).2.2)
  exact .nil

end

omit [Fintype V] in
theorem Good.mem_row (u : Good s) (r : Axis V) (i j : V) :
    j ∈ Stream.row r s i ↔ i ∈ s.item.scope ∧ j ∈ s.item.scope ∧ s.item.low.m i ≠ s.item.low.m j := by
  rw [Stream.row]
  by_cases e : i ∈ s.item.scope
  · rw [if_pos e,List.mem_flatMap]
    constructor
    · rintro ⟨h,m,a⟩
      obtain ⟨v,p,q⟩ := (stage_iff ..).mp a
      exact ⟨e,p,by rwa [q]⟩
    rintro ⟨_,p,v⟩
    exact ⟨_,mem_kids.mpr ⟨u.inside j p,u.fixed j p⟩,(stage_iff ..).mpr ⟨v,p,rfl⟩⟩
  simp [e]

end
end FastLDMI.Tier.Stream
