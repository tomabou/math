import GMP.Bounded.Blocks
import Mathlib.Data.List.Basic

/-!
# First writes and validated sparse destinations

An initialized sparse table can have arbitrary old contents. Across any
sequence of writes, its three physical update destinations are determined
by the keys in first-write order. This includes overwrites by zero. The
address of a *read* checking an untrusted position can still depend on
old contents. The ordinal list is a specification used only in the proof.
-/

namespace GMP.Execution.Bounded.FirstWrites

open GMP.Cost GMP.Structures.Raw ScalarTrace

def record (n : ℕ) (ks : List ℕ) (i : ℕ) : List ℕ :=
  if i < n ∧ i ∉ ks then ks ++ [i] else ks

def order (n : ℕ) (xs : List (ℕ × ℕ)) : List ℕ :=
  (xs.map Prod.fst).foldl (record n) []

variable (F : Type) [Field F] [DecidableEq F]

def after (n : ℕ) (a : Array ℕ) (xs : List (ℕ × ℕ)) : Backing :=
  xs.foldl (fun b x => ((update F).eval (b,x)).1) (n,0,a)

structure Match (n : ℕ) (a : Backing) (ks : List ℕ) : Prop where
  capacity : a.1 = n
  size : a.2.2.size = 3*n
  modeled : ∃ s : Sparse, s.Models a
  count : a.2.1 = ks.length
  marked : ∀ i, Seen a.2 i ↔ i ∈ ks
  index : ∀ i, Seen a.2 i → pos a.2 i = ks.idxOf i

variable {n : ℕ} {a : Backing} {ks : List ℕ}

theorem Match.valid (h : Match n a ks) : Valid n a.2 := by
  obtain ⟨s,e⟩ := h.modeled
  rw [← h.capacity,e.1]
  exact e.2.1

theorem Match.slot_eq (h : Match n a ks) (i : ℕ) : slot a.2 i = ks.idxOf i := by
  by_cases seen : Seen a.2 i
  · exact (ite_eq_left seen).trans (h.index i seen)
  · rw [slot,ite_eq_right seen,h.count,List.idxOf_of_notMem (mt (h.marked i).2 seen)]

private theorem actual (a : Backing) (i v : ℕ) :
    ((update F).eval (a,i,v)).1 = if i < a.1 then (a.1,store a.2 i v) else a := by
  simp only [update,Code.eval,ScalarTerm.eval,ReadView.run,Transfer.run,place_run,
    Index.run,op,pureVal,choose,carry]
  by_cases hi : i < a.1 <;> simp [hi]

theorem Match.step (h : Match n a ks) (i v : ℕ) :
    Match n ((update F).eval (a,i,v)).1 (record n ks i) := by
  obtain ⟨s,e⟩ := h.modeled
  have hm : ∃ t : Sparse, t.Models ((update F).eval (a,i,v)).1 :=
    ⟨_,(update_run F e i v).1⟩
  rw [actual,h.capacity] at hm ⊢
  by_cases hi : i < n
  · rw [ite_eq_left hi] at hm ⊢
    refine ⟨rfl,by simp only [store,Array.size_setIfInBounds,h.size],hm,?_,?_,?_⟩
    · change GMP.Structures.Raw.next a.2 i = _
      by_cases seen : Seen a.2 i <;>
        simp [GMP.Structures.Raw.next,record,hi,h.count,← h.marked i,seen]
    · intro k
      rw [h.valid.store_seen hi,h.marked k]
      by_cases mem : i ∈ ks
      · simp only [record,mem,not_true_eq_false,and_false,ite_false]
        exact or_iff_right_of_imp (fun eq => eq ▸ mem)
      · simp [record,hi,mem,eq_comm,or_comm]
    · intro k seen
      rw [h.valid.store_seen hi] at seen
      rw [h.valid.store_pos hi]
      by_cases eq : i = k
      · subst k
        rw [ite_eq_left rfl,h.slot_eq]
        by_cases mem : i ∈ ks
        · simp [record,mem]
        · simp [record,mem,hi,List.idxOf_append_of_notMem,List.idxOf_of_notMem]
      · have old := seen.resolve_left eq
        rw [ite_eq_right eq,h.index k old]
        unfold record
        split
        · exact (List.idxOf_append_of_mem ((h.marked k).1 old)).symm
        · rfl
  · simpa only [hi,ite_false,record,false_and] using h

/-- Every finite prefix can start with arbitrary contents. -/
theorem history (n : ℕ) (c : Array ℕ) (space : c.size = 3*n) (xs : List (ℕ × ℕ)) :
    Match n (after F n c xs) (order n xs) := by
  induction xs using List.reverseRecOn with
  | nil =>
    refine ⟨rfl,space,⟨_,Table.realizes_make n c space⟩,rfl,?_,?_⟩
    · intro i
      change Seen (0,c) i ↔ i ∈ ([] : List ℕ)
      simp [Seen]
    · intro i seen
      exact (Nat.not_lt_zero _ seen.1).elim
  | append_singleton xs x ih =>
    simpa only [after,order,List.map_append,List.map_singleton,List.foldl_append,
      List.foldl_cons,List.foldl_nil] using ih.step F x.1 x.2

/-- With the current key and value specified, every destination and the
new contents of each destination are independent of all previous values. -/
theorem destinations (n : ℕ) (c : Array ℕ) (space : c.size = 3*n)
    (xs : List (ℕ × ℕ)) (i v : ℕ) (hi : i < n) :
    let a := after F n c xs
    let j := (order n xs).idxOf i
    let u := (update F).eval (a,i,v)
    (update F).Defined (a,i,v) ∧ candidate a.2 i < n ∧ j < n ∧
      u.1.2.2 = ((a.2.2.setIfInBounds (3*i) j).setIfInBounds (3*i+1) v).setIfInBounds
        (3*j+2) i ∧ u.2.length = 50 := by
  have h := history F n c space xs
  obtain ⟨s,e⟩ := h.modeled
  have hs : s.size = n := e.1.symm.trans h.capacity
  refine ⟨update_domain F e i v,row h.valid hi,?_,?_,?_⟩
  · rw [← h.slot_eq]
    exact h.valid.slot_lt hi
  · rw [actual,h.capacity,ite_eq_left hi,← h.slot_eq]
    rfl
  · rw [(update_run F e i v).2,Blocks.write_length,hs,ite_eq_left hi]

theorem rejected (n : ℕ) (c : Array ℕ) (space : c.size = 3*n)
    (xs : List (ℕ × ℕ)) (i v : ℕ) (hi : n ≤ i) :
    let a := after F n c xs
    (update F).Defined (a,i,v) ∧ (update F).eval (a,i,v) = (a,[.compare,.guard]) := by
  have h := history F n c space xs
  obtain ⟨s,e⟩ := h.modeled
  have hs : s.size = n := e.1.symm.trans h.capacity
  refine ⟨update_domain F e i v,Prod.ext ?_ ?_⟩
  · rw [actual,h.capacity,ite_eq_right (Nat.not_lt.mpr hi)]
  · rw [(update_run F e i v).2,hs,updateEvents,ite_eq_right (Nat.not_lt.mpr hi)]

/-- The same two successful writes can leave different candidates for
key two. Its validation can consult different reverse cells without
changing either the answer or the sequence of operation kinds. -/
def two (j : ℕ) : Backing := after F 3 #[0,0,0,0,0,0,j,0,0] [(0,5),(1,6)]

private theorem two_eq (j : ℕ) : two F j = (3,2,#[0,5,0,1,6,1,j,0,0]) := by
  simp only [two,after,List.foldl_cons,List.foldl_nil,actual]
  rfl

theorem different_checks :
    candidate (two F 0).2 2 = 0 ∧ candidate (two F 1).2 2 = 1 ∧
    (load F).eval (two F 0,2) = (0,loadEvents 3 2) ∧
    (load F).eval (two F 1,2) = (0,loadEvents 3 2) := by
  rw [two_eq,two_eq]
  refine ⟨by decide,by decide,?_⟩
  simp only [load,ScalarTerm.eval,data_run,ReadView.run,Index.run,op,pureVal,choose]
  exact ⟨rfl,rfl⟩

end GMP.Execution.Bounded.FirstWrites
