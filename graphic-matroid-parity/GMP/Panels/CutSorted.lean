import GMP.Panels.CutSorting

/-!
# Sorted events as disjoint calendar segments
-/

namespace GMP.Panels.Cuts.Setup

open GMP.Cost GMP.Shell GMP.Reduction.ArrayCode Ancestry Finset

variable {a : Nodes} {L n i j : ℕ} {d : Digit} {l : List ℕ} {r : Groups}

theorem member (e : Enumeration a l) (hi : i < a.size) :
    j ∈ Buckets.bucket (atOwner a) l i ↔ proper a j ∧ (node a j).owner = i := by
  rw [mem_bucket,e,atOwner_eq]
  by_cases h : (node a j).parent = 0
  · simp [h,proper,hi.ne']
  · simp [h,proper]

theorem ordered (v : Valid a L) (e : Enumeration a l) (o : l.Pairwise (Ahead a))
    (hi : i < a.size) : Ordered v.forest (Buckets.bucket (atOwner a) l i) := by
  have sub : (Buckets.bucket (atOwner a) l i).Pairwise (Ahead a) := o.filter _
  refine ⟨fun _ m => ((member e hi).mp m).1,?_,?_⟩
  · exact sub.imp fun h => h.elim (fun lt => lt.le) (fun eq => eq.1.le)
  apply sub.imp_of_mem
  intro j k hj hk prior y left right
  have pj := ((member e hi).mp hj).1
  have pk := ((member e hi).mp hk).1
  change Within (node a j) y at left
  change Within (node a k) y at right
  have start : (node a j).start ≤ (node a k).start := by
    by_contra! gt
    have earlier := (v.nesting k pk j pj gt.le (left.1.trans_lt right.2)).2
    unfold Ahead at prior
    omega
  have stop := (v.nesting j pj k pk start (right.1.trans_lt left.2)).1
  intro x hx
  exact ⟨start.trans hx.1,hx.2.trans_le stop⟩

theorem slices (e : Grouped d l (n+1) r) (hi : i < n) :
    At r.2 (Buckets.offset d l i) (Buckets.bucket d l i) := by
  intro j x h
  rw [← e.slice (Nat.succ_lt_succ hi),Groups.slice,e.offsets.atDigit i (by omega)] at h
  rw [List.getElem?_drop,List.getElem?_take] at h
  split at h
  · rwa [Array.getElem?_toList] at h
  · contradiction

theorem volume (d : Digit) (l : List ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (Buckets.bucket d l i).length = Buckets.offset d l n := by
  induction n with
  | zero => simp [Buckets.offset_zero]
  | succ n ih => rw [sum_range_succ,ih,Buckets.offset_succ]

structure Indexed (v : Valid a L) (G : Scheme v.forest) (r : Groups) : Prop where
  count : G.count = a.size
  lower : ∀ i < G.count, G.lo i = load r.1 i
  upper : ∀ i < G.count, G.hi i = load r.1 (i+1)
  items : ∀ i < G.count, ∀ j, j ∈ G.ids i ↔ proper a j ∧ (node a j).owner = i
  slots : ∀ i < G.count, At r.2 (G.lo i) (G.ids i)
  ranges : ∀ i < G.count, G.hi i = G.lo i + (G.ids i).length ∧ G.hi i ≤ r.2.size
  total : ∑ i ∈ range G.count, (G.ids i).length ≤ a.size

theorem Directory.indexed (h : Directory a r) (v : Valid a L) :
    ∃ G : Scheme v.forest, Indexed v G r := by
  obtain ⟨l,e,len,o,grouped⟩ := h.source
  let d := atOwner a
  let G : Scheme v.forest := {
    count := a.size
    lo := Buckets.offset d l
    hi := fun i => Buckets.offset d l (i+1)
    ids := Buckets.bucket d l
    proper := fun _ hi => ordered v e o hi
    separate := by
      intro i _ j _ ne
      rcases ne.lt_or_gt with ij|ji
      · exact Or.inl (Buckets.offset_mono d l ij)
      · exact Or.inr (Buckets.offset_mono d l ji) }
  refine ⟨G,rfl,fun i hi => (grouped.offsets.atDigit i (Nat.lt_succ_of_lt hi)).symm,
    fun i hi => (grouped.offsets.atDigit (i+1) (Nat.succ_lt_succ hi)).symm,
    fun _ hi _ => member e hi,fun _ hi => slices grouped hi,?_,?_⟩
  · intro i _
    exact ⟨Buckets.offset_succ d l i,(Buckets.offset_le d l _).trans_eq grouped.size.symm⟩
  · change ∑ i ∈ range a.size, (Buckets.bucket d l i).length ≤ a.size
    rw [volume]
    exact (Buckets.offset_le d l _).trans_eq len

end GMP.Panels.Cuts.Setup
