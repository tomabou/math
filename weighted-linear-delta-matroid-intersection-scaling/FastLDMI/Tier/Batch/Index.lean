import FastLDMI.Tier.Batch.Core

/-!
# Bucketing a set of indices

A single pass builds all the lists. Entries obey the original index order
and occur at most once, across all lists.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Batch
open Polar Bundle Arbor Polar.Frontier Pulse
noncomputable section

variable {V K : Type} [Field K] [DecidableEq V] {h i j : V}


def stamp (p : V → Pulse (Option V)) (i : V) : Pulse (V × Option V) := do
  let a ← p i
  join i a

def enlist (a : V × Option V) (l : V → List V) : Pulse (V → List V) := do
  let j ← snd a
  Pulse.cases j (fun _ => ref l) fun k => do
    let i ← fst a
    let s ← read l k
    let s' ← Pulse.cons i s
    Pulse.put l k s'

def bucket (d : Axis V) (p : V → Pulse (Option V)) : Pulse (V → List V) := do
  let u ← tab d fun _ => ref ([] : List V)
  roll d.indices (stamp p) u enlist

omit [DecidableEq V] in
theorem stamp_time (p : V → Pulse (Option V)) (i : V) :
    (stamp p i).time = (p i).time + 5 := by
  simp only [stamp,bind_time,Pulse.join]

theorem enlist_time (a : V × Option V) (l : V → List V) :
    (enlist a l).time ≤ 24 := by
  simp only [enlist,bind_time,Pulse.snd]
  cases a.2 <;> simp [Pulse.cases,Pulse.fst,Pulse.read,Pulse.put,Pulse.cons]

theorem bucket_time (d : Axis V) {p : V → Pulse (Option V)} {n : ℕ}
    (t : ∀ i, (p i).time ≤ n) :
    (bucket d p).time ≤ 8+d.len*(n+40) := by
  have a : ∀ i, (stamp p i).time ≤ n+5 :=
    fun i => (stamp_time p i).trans_le (Nat.add_le_add_right (t i) _)
  have b := tab_le d (p:= fun _ => ref ([] : List V)) (n:=1) (fun _ => le_rfl)
  rw [bucket,bind_time]
  refine (Nat.add_le_add (Nat.add_le_add_right b _) (roll_le _ _ _ a enlist_time)).trans ?_
  change 4+d.len*5+1+(3+d.len*(n+5+24+6)) ≤ _
  ring_nf
  omega

theorem enlist_val (p : V → Pulse (Option V)) (i : V) (l : V → List V) (h : V) :
    (enlist (stamp p i).val l).val h =
      if (p i).val = some h then i :: l h else l h := by
  simp only [enlist,stamp,bind_val,Pulse.join,Pulse.snd]
  cases (p i).val with
  | none => simp [Pulse.cases]
  | some k =>
    by_cases e : k = h
    · subst k; simp [Pulse.cases,Pulse.fst,Pulse.read,Pulse.put,Pulse.cons]
    simp [Pulse.cases,Pulse.fst,Pulse.read,Pulse.put,Pulse.cons,e,Ne.symm e]

theorem bucket_val (d : Axis V) (p : V → Pulse (Option V)) (h : V) :
    (bucket d p).val h = d.indices.filter (fun i => decide ((p i).val = some h)) := by
  simp only [bucket,bind_val,tab_val,ref_val,roll_val]
  generalize d.indices = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons,enlist_val,ih,List.filter_cons]
    simp

theorem bucket_nodup (d : Axis V) (p : V → Pulse (Option V)) (h : V) :
    ((bucket d p).val h).Nodup := by
  rw [bucket_val]
  exact d.nodup.filter _

theorem mem_bucket (d : Axis V) (p : V → Pulse (Option V)) (h i : V) :
    i ∈ (bucket d p).val h ↔ (p i).val = some h := by
  simp [bucket_val,d.contains]

theorem bucket_entire [Fintype V] (d : Axis V) (p : V → Pulse (Option V)) :
    ∑ h, ((bucket d p).val h).length ≤ d.len := by
  let f (h : V) := ((bucket d p).val h).toFinset
  have e : ∀ h, (f h).card = ((bucket d p).val h).length :=
    fun h => List.toFinset_card_of_nodup (bucket_nodup d p h)
  have g : ((univ : Finset V) : Set V).PairwiseDisjoint f := by
    intro h _ k _ n
    apply Finset.disjoint_left.mpr
    intro i s t
    simp only [f,List.mem_toFinset,mem_bucket] at s
    simp only [f,List.mem_toFinset,mem_bucket] at t
    exact n (Option.some.inj (s.symm.trans t))
  rw [← show ∑ h, (f h).card = _ from Finset.sum_congr rfl (fun h _ => e h),
    ← Finset.card_biUnion g,d.length_eq]
  exact card_le_univ _

end
end FastLDMI.Tier.Batch
