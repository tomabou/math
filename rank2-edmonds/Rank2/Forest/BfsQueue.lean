import Rank2.Forest.BfsLists

/-! Fixed-size FIFO queue and per-vertex records. A vertex is appended
only at its first visit. Retired entries stay in the queue as history,
so the proof that the array never overflows uses no dynamic resizing. -/
set_option autoImplicit false
namespace Rank2.Forest.Bfs
open Graph
variable {m d : ℕ}

structure Ticket (m : ℕ) where
  seen : Bool
  root : Fin m
  parent : Fin m
  depth : ℕ

structure Scan (m : ℕ) where
  label : Fin m → Ticket m
  queue : Fin m → Fin m
  front : ℕ
  back : ℕ
  next : ℕ

namespace Scan
variable {s : Scan m} {u v : Fin m} {i j : ℕ}

def start (m : ℕ) : Scan m :=
  ⟨fun v => ⟨false,v,v,0⟩, id, 0, 0, 0⟩

def retire (s : Scan m) : Scan m := {s with front := s.front + 1}
def advance (s : Scan m) : Scan m := {s with next := s.next + 1}

def change (s : Scan m) (v u : Fin m) : Scan m :=
  {s with label := Function.update s.label v {s.label v with parent := u}}

variable [NeZero m]

def slot (i : ℕ) : Fin m := if h : i < m then ⟨i,h⟩ else 0

@[simp] theorem val_slot (h : i < m) : (slot (m := m) i).val = i := by
  rw [slot,dite_eq_left h]

@[simp] theorem slot_val (v : Fin m) : slot v.val = v := by
  exact Fin.ext (val_slot v.isLt)

def get (s : Scan m) (i : ℕ) : Fin m := s.queue (slot i)
def top (s : Scan m) : Fin m := s.get s.front

def add (s : Scan m) (v r u : Fin m) (k : ℕ) : Scan m :=
  {s with
    label := Function.update s.label v ⟨true,r,u,k⟩
    queue := Function.update s.queue (slot s.back) v
    back := s.back + 1}

def seed (s : Scan m) (v : Fin m) : Scan m :=
  (s.add v v v 0).advance

def discover (s : Scan m) (v : Fin m) : Scan m :=
  s.add v (s.label s.top).root s.top ((s.label s.top).depth+1)

def scanRoot (s : Scan m) : Scan m :=
  if s.next+1 ≤ m then
    let v : Fin m := slot s.next
    if (s.label v).seen then s.advance else s.seed v
  else s

def visit (s : Scan m) (v : Fin m) : Scan m :=
  if (s.label v).seen then
    if (s.label s.top).depth+1 ≤ (s.label v).depth ∧ s.top ≤ (s.label v).parent
    then s.change v s.top else s
  else s.discover v

@[simp] theorem get_back (s : Scan m) (v r u : Fin m) (k : ℕ) :
    (s.add v r u k).get s.back = v := by
  simp [add,get]

@[simp] theorem get_before (h : s.back < m) (hi : i < s.back)
    (v r u : Fin m) (k : ℕ) : (s.add v r u k).get i = s.get i := by
  have hn : slot (m := m) i ≠ slot s.back := by
    intro e
    have he := congrArg Fin.val e
    rw [val_slot (hi.trans h),val_slot h] at he
    exact hi.ne he
  exact Function.update_of_ne hn _ _

@[simp] theorem label_add (s : Scan m) (v r u : Fin m) (k : ℕ) :
    (s.add v r u k).label v = ⟨true,r,u,k⟩ := Function.update_self ..

@[simp] theorem label_add_ne (h : u ≠ v) (s : Scan m) (r w : Fin m) (k : ℕ) :
    (s.add v r w k).label u = s.label u := Function.update_of_ne h _ _

structure Queue (s : Scan m) : Prop where
  order : s.front ≤ s.back
  limit : s.back ≤ m
  listed : ∀ i < s.back, (s.label (s.get i)).seen = true
  complete : ∀ v, (s.label v).seen = true → ∃ i < s.back, s.get i = v
  unique : ∀ i < s.back, ∀ j < s.back, s.get i = s.get j → i = j

theorem Queue.room (h : s.Queue) (hv : (s.label v).seen = false) : s.back < m := by
  by_contra! hn
  have he := le_antisymm h.limit hn
  have hinj : Function.Injective s.queue := by
    intro a b hab
    exact Fin.ext (h.unique _ (he.symm ▸ a.isLt) _ (he.symm ▸ b.isLt) (by simpa [get]))
  obtain ⟨a,rfl⟩ := Finite.surjective_of_injective hinj v
  have ha := h.listed a.val (by rw [he]; exact a.isLt)
  simp [get,hv] at ha

theorem Queue.fresh (h : s.Queue) (hv : (s.label v).seen = false)
    (hi : i < s.back) : s.get i ≠ v := by
  intro he
  have hm := h.listed i hi
  rw [he,hv] at hm
  contradiction

theorem Queue.add (h : s.Queue) (hv : (s.label v).seen = false)
    (r u : Fin m) (k : ℕ) : (s.add v r u k).Queue := by
  have hb := h.room hv
  refine ⟨h.order.trans (Nat.le_succ _),hb,?_,?_,?_⟩
  · intro i hi
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl|hlt
    · rw [get_back,label_add]
    · rw [get_before hb hlt,label_add_ne (h.fresh hv hlt)]
      exact h.listed i hlt
  · intro a ha
    by_cases he : a = v
    · exact ⟨s.back,Nat.lt_succ_self _,by rw [he,get_back]⟩
    rw [label_add_ne he] at ha
    obtain ⟨i,hi,hi'⟩ := h.complete a ha
    exact ⟨i, Nat.lt_succ_of_lt hi, (get_before hb hi ..).trans hi'⟩
  · intro i hi j hj he
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl|hlt <;>
      rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl|hlt'
    · rfl
    · rw [get_back,get_before hb hlt'] at he
      exact (h.fresh hv hlt' he.symm).elim
    · rw [get_before hb hlt,get_back] at he
      exact (h.fresh hv hlt he).elim
    · rw [get_before hb hlt,get_before hb hlt'] at he
      exact h.unique i hlt j hlt' he

theorem Queue.current (h : s.Queue) (ht : s.front < s.back) :
    (s.label s.top).seen = true := h.listed _ ht

theorem Queue.retire (h : s.Queue) (ht : s.front < s.back) : s.retire.Queue :=
  ⟨ht,h.limit,h.listed,h.complete,h.unique⟩

theorem Queue.advance (h : s.Queue) : s.advance.Queue :=
  ⟨h.order,h.limit,h.listed,h.complete,h.unique⟩

omit [NeZero m] in
theorem change_seen (s : Scan m) (v u a : Fin m) :
    ((s.change v u).label a).seen = (s.label a).seen := by
  by_cases he : a = v <;> simp [change,he]

omit [NeZero m] in
theorem change_root (s : Scan m) (v u a : Fin m) :
    ((s.change v u).label a).root = (s.label a).root := by
  by_cases he : a = v <;> simp [change,he]

omit [NeZero m] in
theorem change_depth (s : Scan m) (v u a : Fin m) :
    ((s.change v u).label a).depth = (s.label a).depth := by
  by_cases he : a = v <;> simp [change,he]

theorem Queue.change (h : s.Queue) (v u : Fin m) : (s.change v u).Queue :=
  ⟨h.order,h.limit,fun i hi => (change_seen ..).trans (h.listed i hi),
    fun a ha => h.complete a ((change_seen ..).symm.trans ha),h.unique⟩

end Scan

end Rank2.Forest.Bfs
