import GMP.Structures.Auto
import GMP.Reduction.Array.Base

/-!
# Scalar reads on a bounded-degree tree and its cluster tree

All incidence lists, tree vertices, edge ranks and cluster nodes use
one-based numeric names with zero for an absent child or port. The
input name zero is exceptional. It denotes the dummy edge and has a
real, positive leaf rank. Preorder numbers of the original graph
vertices still start at zero.
-/

namespace GMP.Cluster

open GMP.Cost

abbrev Interval := ℕ × ℕ
abbrev Ports := ℕ × ℕ × ℕ

/-- Basic-name to leaf rank, cut interval by rank, incidences by vertex. -/
abbrev Mesh := Array ℕ × Array Interval × Array Ports

/-- Parent, depth, two children, leaf interval and two boundary vertices. -/
abbrev Node := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def nullNode : Node := (0,0,0,0,0,0,0,0)

namespace Node

def parent (a : Node) := a.1
def depth (a : Node) := a.2.1
def left (a : Node) := a.2.2.1
def right (a : Node) := a.2.2.2.1
def first (a : Node) := a.2.2.2.2.1
def past (a : Node) := a.2.2.2.2.2.1
def boundaryA (a : Node) := a.2.2.2.2.2.2.1
def boundaryB (a : Node) := a.2.2.2.2.2.2.2
def extent (a : Node) := (first a,past a)
def owns (a : Node) (e : ℕ) := first a ≤ e ∧ e < past a

end Node

/-- First visit, (length, offset) of power-of-two ranges, (depth, node)
of the minimum in each range. -/
abbrev RMQ := Array ℕ × Array Interval × Array Interval

/-- Root name, records, node corresponding to each leaf rank, ancestors. -/
abbrev Hierarchy := ℕ × Array Node × Array ℕ × RMQ

abbrev Store := Mesh × Hierarchy

def leaf (s : Store) (e : ℕ) := read s.1.1 e 0

def vertex (_ : Store) (p : ℕ) :=
  Cost.bind (Cost.mul 2 p) fun x =>
  Cost.add x 4

def links (s : Store) (x : ℕ) := read s.1.2.2 x (0,0,0)

def mark (s : Store) (x : ℕ) :=
  Cost.bind (links s x) fun p =>
  ret p.1

def contains (I : Interval) (x : ℕ) :=
  Cost.bind (Cost.le I.1 x) fun lo =>
  Cost.bind (Cost.lt x I.2) fun hi =>
  conj lo hi

def xor (a b : Bool) :=
  branch (ret a) (fun _ => neg b) (fun _ => ret b)

def path (s : Store) (e x y : ℕ) :=
  Cost.bind (read s.1.2.1 e (0,0)) fun cut =>
  Cost.bind (contains cut x) fun u =>
  Cost.bind (contains cut y) fun v =>
  xor u v

def treeNode (s : Store) (i : ℕ) := read s.2.2.1 i nullNode

def leafNode (s : Store) (e : ℕ) := read s.2.2.2.1 e 0

def root (s : Store) := ret s.2.1

def span (s : Store) (i e : ℕ) :=
  Cost.bind (treeNode s i) fun a =>
  contains (Node.extent a) e

def below (s : Store) (i e : ℕ) :=
  Cost.bind (treeNode s i) fun a =>
  branch (span s (Node.left a) e) (fun _ => ret (Node.left a)) fun _ =>
  branch (span s (Node.right a) e) (fun _ => ret (Node.right a)) fun _ =>
  ret 0

namespace RMQ

def best (a b : Interval) :=
  branch (Cost.le a.1 b.1) (fun _ => ret a) (fun _ => ret b)

def readMin (r : RMQ) (i j : ℕ) :=
  Cost.bind (Cost.sub j i) fun len =>
  Cost.bind (Cost.add len 1) fun count =>
  Cost.bind (read r.2.1 count (0,0)) fun p =>
  Cost.bind (Cost.add p.2 i) fun left =>
  Cost.bind (Cost.add left count) fun past =>
  Cost.bind (Cost.sub past p.1) fun right =>
  Cost.bind (read r.2.2 left (0,0)) fun a =>
  Cost.bind (read r.2.2 right (0,0)) fun b =>
  Cost.bind (best a b) fun ans =>
  ret ans.2

def query (r : RMQ) (u v : ℕ) :=
  Cost.bind (read r.1 u 0) fun i =>
  Cost.bind (read r.1 v 0) fun j =>
  branch (Cost.le i j) (fun _ => readMin r i j) (fun _ => readMin r j i)

end RMQ

def lca (s : Store) (u v : ℕ) :=
  RMQ.query s.2.2.2.2 u v

def node (s : Store) (i : ℕ) := (treeNode s i).1

def owns (s : Store) (i e : ℕ) := Node.owns (node s i) e

def cut (s : Store) (e : ℕ) := s.1.2.1[e]?.getD (0,0)

def inside (I : Interval) (x : ℕ) := I.1 ≤ x ∧ x < I.2

theorem contains_spec (I : Interval) (x : ℕ) :
    ((contains I x).1 = true ↔ inside I x) ∧ (contains I x).2 = 5 := by
  simp [contains,Cost.bind,Cost.le,Cost.lt,conj,inside]

theorem span_spec (s : Store) (i e : ℕ) :
    ((span s i e).1 = true ↔ owns s i e) ∧ (span s i e).2 = 7 := by
  exact contains_spec (Node.extent (node s i)) e |>.1 |> fun h => ⟨h,rfl⟩

theorem xor_spec (a b : Bool) :
    ((xor a b).1 = true ↔ ¬ (a = true ↔ b = true)) ∧ (xor a b).2 ≤ 2 := by
  cases a <;> cases b <;> decide

theorem path_spec (s : Store) (e x y : ℕ) :
    ((path s e x y).1 = true ↔ ¬ (inside (cut s e) x ↔ inside (cut s e) y)) ∧
    (path s e x y).2 ≤ 16 := by
  obtain ⟨eq,c⟩ := xor_spec (contains (cut s e) x).1 (contains (cut s e) y).1
  rw [(contains_spec _ _).1,(contains_spec _ _).1] at eq
  refine ⟨eq,?_⟩
  change 1+(5+(5+(xor (contains (cut s e) x).1 (contains (cut s e) y).1).2+1)+1)+1 ≤ 16
  omega


theorem branchCost {α : Type} (b : Run Bool) (yes no : Unit → Run α) :
    (branch b yes no).2 = b.2 + (if b.1 then (yes ()).2 else (no ()).2) + 1 := by
  simp only [branch]
  split <;> rfl

theorem below_le (s : Store) (i e : ℕ) : (below s i e).2 ≤ 18 := by
  simp only [below,Cost.bind_cost,branchCost,ret,treeNode,Cost.read,span,contains,
    Cost.le,Cost.lt,conj,ite_self]
  split <;> decide

theorem lca_cost (s : Store) (u v : ℕ) : (lca s u v).2 = 25 := by
  simp only [lca,RMQ.query,RMQ.readMin,RMQ.best,branchCost,Cost.bind_cost,ret,Cost.le,
    Cost.read,Cost.add,Cost.sub,ite_self]

end GMP.Cluster
