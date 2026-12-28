import GMP.Tree.Links

/-!
# Building the traversal lists in linear time

There is a fixed pair of slots for each input edge, including unselected
edges. The scan only links the slots belonging to selected labels.
-/

namespace GMP.Tree

open GMP.Cost GMP.Reduction.ArrayCode

def addEdge (b : Outer.Board) (i : ℕ) (z : Links) :=
  branch (picked b i) (fun _ =>
    Cost.bind (Cost.mul 2 i) fun start =>
    Cost.bind (edgeAt b.1.2 start) fun x =>
    Cost.bind (Cost.add start 1) fun j =>
    Cost.bind (Cost.add start 2) fun k =>
    Cost.bind (Cost.add i 1) fun id =>
    pairLinks j k x.1 x.2 id z)
    (fun _ => ret z)

def build (b : Outer.Board) (len twice : ℕ) :=
  Cost.bind (alloc len (0,0,0)) fun a =>
  Cost.bind (alloc b.1.1 0) fun heads =>
  loop twice (addEdge b) (a,heads)

def adjacency (b : Outer.Board) :=
  Cost.bind (size b.2) fun m =>
  Cost.bind (Cost.mul 2 m) fun twice =>
  Cost.bind (Cost.mul 2 twice) fun four =>
  Cost.bind (Cost.add four 1) fun len =>
  build b len twice

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s : Finset (Fin m)}

structure PartialLists (G : Instance (Fin n) (Fin m)) (s : Finset (Fin m))
    (i : ℕ) (z : Links) : Prop where
  lists : ∃ q : Inbox n m, Inbox.Offers G (prefixSet s i) q ∧
    q.size ≤ 2*i ∧ Represents q (2*i) z

theorem addEdge_spec (i : ℕ) (hi : i < 2*m) (z : Links)
    (h : PartialLists G s i z) :
    PartialLists G s (i+1) (addEdge (board G s) i z).1 ∧
    (addEdge (board G s) i z).2 ≤ 30 := by
  obtain ⟨q,off,sz,rep⟩ := h.lists
  obtain ⟨e,rfl⟩ := at_slot hi
  rw [addEdge,picked_eq]
  by_cases mem : e ∈ Instance.positions s
  · simp only [branch,decide_eq_true mem,ite_true,Cost.bind,Cost.mul,Cost.add,slot_read,
      edgeIndex,slot_eq,pairLinks_cost]
    have next : prefixSet s (slot e+1) = insert e (prefixSet s (slot e)) := by
      rw [prefix_succ,ite_eq_left mem]
    refine ⟨⟨Inbox.both G q e,?_,?_,?_⟩,by decide⟩
    · rw [← slot_eq,next]
      exact off.add e
    · rw [Inbox.size_both,← slot_eq]
      omega
    rw [← slot_eq e,show 2*(slot e+1) = 2*slot e+2 by omega]
    exact rep.pair (by omega) G e
  simp only [branch,decide_eq_false mem,Bool.false_eq_true,ite_false,ret]
  exact ⟨⟨q,by rw [prefix_succ,ite_eq_right mem]; exact off,by omega,rep.weaken (by omega)⟩,
    by decide⟩

theorem adjacency_spec (G : Instance (Fin n) (Fin m)) (s : Finset (Fin m)) :
    let z := adjacency (board G s)
    (∃ q : Inbox n m, Inbox.Offers G (Instance.positions s) q ∧ q.size ≤ 4*m ∧
      Represents q (4*m) z.1) ∧
    z.2 ≤ 16 + 3*n + 76*m := by
  have init : PartialLists G s 0
      (Array.replicate (4*m+1) (0,0,0),Array.replicate n 0) :=
    ⟨Inbox.empty n m,by rw [prefix_zero]; exact Inbox.offers_empty _,by simp,Represents.init _ _⟩
  obtain ⟨ok,cost⟩ := loop_bound (PartialLists G s) init addEdge_spec
  obtain ⟨q,off,sz,rep⟩ := ok.lists
  rw [prefix_all] at off
  have twice : 2*(2*m) = 4*m := by omega
  rw [twice] at sz rep
  have msize : (board G s).2.size = m := GMP.size_mask s
  have nsize : (board G s).1.1 = n := rfl
  simp only [adjacency,Cost.bind,size,Cost.mul,Cost.add,msize,twice,build,nsize,alloc]
  exact ⟨⟨q,off,sz,rep⟩,by omega⟩

end GMP.Tree
