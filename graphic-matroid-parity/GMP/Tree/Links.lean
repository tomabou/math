import GMP.Tree.Slots

/-!
# The linked representation of pending incidences

Each directed incidence receives one fixed scalar record. A record
stores the target, the edge name, and the next pointer. The head
array is both the list directory and the traversal cursor.
-/

namespace GMP.Tree

open GMP.Cost GMP.Reduction.ArrayCode

abbrev Arc := ℕ × ℕ × ℕ
abbrev Links := Array Arc × Array ℕ

def arc (a : Array Arc) (j : ℕ) := a[j]?.getD (0,0,0)

variable {n m : ℕ} {u v : Fin n} {e : Edge m} {q : Inbox n m} {r : Entries n m}
  {k j : ℕ} {a : Array Arc} {z : Links}

inductive Chain (a : Array Arc) (k : ℕ) : ℕ → Entries n m → Prop
  | nil : Chain a k 0 []
  | cons {v : Fin n} {e : Edge m} {j i : ℕ} {r : Entries n m} :
      1 ≤ j → j ≤ k → arc a j = (v.val,inputId e,i) → Chain a k i r →
      Chain a k j ((v,e) :: r)

namespace Chain

theorem change {a' : Array Arc} {k' : ℕ} (h : Chain a k j r)
    (le : k ≤ k') (agree : ∀ i ≤ k, arc a' i = arc a i) : Chain a' k' j r := by
  induction h with
  | nil => exact .nil
  | cons pos bound eq _ ih => exact .cons pos (bound.trans le) ((agree _ bound).trans eq) ih

theorem extend (h : Chain a k j r) (x : Arc) :
    Chain (a.setIfInBounds (k+1) x) (k+1) j r := by
  apply h.change (Nat.le_succ _)
  intro i hi
  simp [arc,show k+1 ≠ i by omega]

theorem head (h : Chain a k j ((v,e)::r)) :
    1 ≤ j ∧ ∃ i, arc a j = (v.val,inputId e,i) ∧ Chain a k i r := by
  cases h with
  | cons pos _ eq rest => exact ⟨pos,_,eq,rest⟩

theorem zero (h : Chain (n := n) (m := m) a k j []) : j = 0 := by cases h; rfl

end Chain

structure Represents (q : Inbox n m) (k : ℕ) (z : Links) : Prop where
  records : z.1.size = 4*m+1
  heads : z.2.size = n
  chain : ∀ x, Chain z.1 k (load z.2 x.val) (q x)

/-- Insert the next directed incidence into the head list of vertex `u`. -/
def link (j u v name : ℕ) (z : Links) :=
  Cost.bind (Cost.read z.2 u 0) fun tail =>
  Cost.bind (Cost.edit (z.2,z.1) j (v,name,tail)) fun y =>
  Cost.edit (y.2,y.1) u j

def pairLinks (j k u v name : ℕ) (z : Links) :=
  Cost.bind (link j u v name z) (link k v u name)

theorem link_eq (j u v name : ℕ) (z : Links) :
    link j u v name z =
      ((z.1.setIfInBounds j (v,name,load z.2 u),z.2.setIfInBounds u j),5) := rfl

theorem pairLinks_cost (j k u v name : ℕ) (z : Links) :
    (pairLinks j k u v name z).2 = 11 := rfl

namespace Represents

theorem init (n m : ℕ) : Represents (Inbox.empty n m) 0
    (Array.replicate (4*m+1) (0,0,0),Array.replicate n 0) := by
  refine ⟨Array.size_replicate,Array.size_replicate,?_⟩
  intro x
  simp only [load_replicate,Inbox.empty]
  exact .nil

theorem weaken (h : Represents q k z) (le : k ≤ j) : Represents q j z :=
  ⟨h.records,h.heads,fun x => (h.chain x).change le (fun _ _ => rfl)⟩

theorem push (h : Represents q k z) (hk : k < 4*m) (u v : Fin n) (e : Edge m) :
    Represents (Inbox.push q u v e) (k+1) (link (k+1) u.val v.val (inputId e) z).1 := by
  rw [link_eq]
  refine ⟨Array.size_setIfInBounds.trans h.records,Array.size_setIfInBounds.trans h.heads,?_⟩
  intro x
  have hu : u.val < z.2.size := by rw [h.heads]; exact u.isLt
  have pos : k+1 < z.1.size := by rw [h.records]; omega
  simp only [load_write _ _ _ _ hu,Fin.val_inj]
  by_cases eq : u = x
  · subst x
    simp only [ite_true,Inbox.push,Function.update_self]
    exact .cons (by omega) le_rfl (by simp [arc,pos]) ((h.chain u).extend _)
  simp only [ite_eq_right eq,Inbox.push,Function.update_of_ne (Ne.symm eq)]
  exact (h.chain x).extend _

theorem pair (h : Represents q k z) (hk : k+1 < 4*m)
    (G : Instance (Fin n) (Fin m)) (e : Edge m) :
    Represents (Inbox.both G q e) (k+2)
      (pairLinks (k+1) (k+2) (G.edge e).1.val (G.edge e).2.val (inputId e) z).1 :=
  (h.push (by omega) (G.edge e).1 (G.edge e).2 e).push hk _ _ _

theorem pop (h : Represents q k z) (u : Fin n) (rest : Chain z.1 k j r) :
    Represents (Function.update q u r) k (z.1,z.2.setIfInBounds u.val j) := by
  refine ⟨h.records,Array.size_setIfInBounds.trans h.heads,?_⟩
  intro x
  have hu : u.val < z.2.size := by rw [h.heads]; exact u.isLt
  simp only [load_write _ _ _ _ hu,Fin.val_inj]
  by_cases eq : u = x
  · subst x
    simpa using rest
  simpa only [ite_eq_right eq,Function.update_of_ne (Ne.symm eq)] using h.chain x

end Represents

end GMP.Tree
