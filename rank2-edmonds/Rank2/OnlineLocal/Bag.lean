import Rank2.OnlineLocal.SparseScan

/-! Sparse ordered sets with a cached cardinality. The view as a
finite set and its sorted list is used only in proof indices. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal
open Online Online.Address Sparse

structure Bag (I : Type) [Address I] where
  root : Node I
  fit : root.Shape (Sparse.levels (span I)) 0
  count : ℕ
  length : count = root.elems.length

namespace Bag
variable {I : Type} [Address I] [DecidableEq I]

def empty (I : Type) [Address I] : Bag I := ⟨.nil,.nil,0,rfl⟩

def list (s : Bag I) := s.root.scan []

def has (s : Bag I) (i : I) : Run Bool :=
  let q := thresholds (span I)
  let u := Node.read q.val (key i) s.root
  ⟨u.val.isSome,q.work+u.work+16,max q.peak u.peak⟩

def view (s : Bag I) : Finset I := s.root.elems.toFinset

@[simp] theorem view_empty : (empty I).view = ∅ := by simp [view,empty,Node.elems]

theorem card (s : Bag I) : s.view.card = s.count :=
  (List.toFinset_card_of_nodup s.fit.nodup).trans s.length.symm

theorem list_val (s : Bag I) : s.list.val = Online.ordered s.view := s.fit.listed

omit [DecidableEq I] in
theorem cap (i : I) : key i < 2^(Sparse.levels (span I)) := (Address.lt i).trans (Sparse.fits _)

@[simp] theorem member (s : Bag I) (i : I) : (s.has i).val = true ↔ i ∈ s.view := by
  simp only [view,has,(thresholds_ok _).1,List.mem_toFinset]
  simpa only [Nat.sub_zero,Nat.zero_add] using
    s.fit.lookup (i:=i) (Nat.zero_le _) (by rw [Nat.zero_add];exact cap _)

def touched (s : Bag I) (i : I) (b : Bool) :=
  (thresholds (span I)).bind fun l => Node.edit (if b then some i else none) l (key i) s.root

omit [DecidableEq I] in
theorem touched_ok (s : Bag I) (i : I) (b : Bool) :
    (s.touched i b).val.Shape (Sparse.levels (span I)) 0 := by
  simp only [touched,Run.bind_val,(thresholds_ok _).1]
  exact s.fit.edit_ok b (Nat.zero_le _) ((cap i).trans_le (Nat.le_add_left ..))

theorem touched_set (s : Bag I) (i : I) (b : Bool) :
    (s.touched i b).val.elems.toFinset = if b then insert i s.view else s.view.erase i := by
  ext j
  have ht := (s.touched_ok i b).lookup (i:=j) (Nat.zero_le _) (by rw [Nat.zero_add];exact cap _)
  have hs := s.fit.lookup (i:=j) (Nat.zero_le _) (by rw [Nat.zero_add];exact cap _)
  rw [Nat.sub_zero] at ht hs
  rw [List.mem_toFinset,← ht,touched,Run.bind_val,(thresholds_ok _).1,Node.read_edit _ _ _ _ _ (cap _) (cap _)]
  cases b <;> by_cases h : j = i <;> simp [h,hs,view]

def change (b old : Bool) (n : ℕ) :=
  if b then if old then n else n+1 else if old then n-1 else n

theorem changed (s : Bag I) (i : I) (b : Bool) :
    change b (s.has i).val s.count = (s.touched i b).val.elems.length := by
  rw [← List.toFinset_card_of_nodup (s.touched_ok i b).nodup,touched_set,← card s]
  cases b <;> by_cases h : i ∈ s.view
  · simp [change,h,Finset.card_erase_of_mem h]
  · simp [change,h]
  · simp [change,h]
  · simp [change,h]

def put (s : Bag I) (i : I) (b : Bool) : Run (Bag I) :=
  let t := s.touched i b
  let a := s.has i
  ⟨⟨t.val,s.touched_ok i b,change b a.val s.count,s.changed i b⟩,
    t.work+a.work+28,max t.peak a.peak⟩

@[simp] theorem put_true (s : Bag I) (i : I) :
    (s.put i true).val.view = insert i s.view := s.touched_set i true

@[simp] theorem put_false (s : Bag I) (i : I) :
    (s.put i false).val.view = s.view.erase i := s.touched_set i false

end Bag
end Rank2.OnlineLocal
