import GMP.Cluster.Read
import GMP.Tree.Chart

/-!
# Interface of the cluster decomposition

Each cluster is named by an integer and owns a nonempty interval of
leaf ranks. Its record carries the exact boundary vertices, padded with
zero. The path table gives the edge whose fundamental cut separates
a pair of vertices. No terminal list or incidence table is assumed to
have been preprocessed outside the algorithm.
-/

namespace GMP.Cluster

abbrev Valid (N x : ℕ) := 1 ≤ x ∧ x ≤ N

def touches (s : Store) (x e : ℕ) :=
  e = (links s x).1.1 ∨ e = (links s x).1.2.1 ∨ e = (links s x).1.2.2

def ancestor (s : Store) (a b : ℕ) :=
  (node s a).first ≤ (node s b).first ∧ (node s b).past ≤ (node s a).past

def branchAt (s : Store) (i j : ℕ) :=
  j = (node s i).left ∨ j = (node s i).right

def externalAt (s : Store) (i x : ℕ) :=
  x = (node s i).boundaryA ∨ x = (node s i).boundaryB

def Boundary (s : Store) (N i x : ℕ) :=
  (∃ e, Valid N e ∧ touches s x e ∧ owns s i e) ∧
  (∃ f, Valid N f ∧ touches s x f ∧ ¬ owns s i f)

structure Incidence (s : Store) (N : ℕ) : Prop where
  null : cut s 0 = (0,0)
  outside : ∀ e, Valid N e → ¬ inside (cut s e) 1
  start : ∀ x, Valid (N+1) x → Valid N (mark s x).1
  port : ∀ x, Valid (N+1) x → ∀ e, touches s x e → e ≤ N
  unique : ∀ x, Valid (N+1) x → let p := (links s x).1
    p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ (p.2.1 = p.2.2 → p.2.1 = 0)
  ends : ∀ f, Valid N f → ∃ u v, Valid (N+1) u ∧ Valid (N+1) v ∧ u ≠ v ∧
    (∀ x, Valid (N+1) x → (touches s x f ↔ x = u ∨ x = v)) ∧
    ∀ e, Valid N e → ((path s e u v).1 = true ↔ e = f)

structure Split (s : Store) (K i : ℕ) : Prop where
  left : Valid K (node s i).left
  right : Valid K (node s i).right
  first : (node s (node s i).left).first = (node s i).first
  join : (node s (node s i).left).past = (node s (node s i).right).first
  past : (node s (node s i).right).past = (node s i).past

structure Layout (s : Store) (N K H : ℕ) : Prop where
  positive : 0 < N
  count : K = 2*N-1
  top : (root s).1 = K
  null : node s 0 = nullNode
  full : (node s K).extent = (1,N+1)
  origin : (node s K).depth = 0 ∧ (node s K).parent = 0
  range : ∀ i, Valid K i → 1 ≤ (node s i).first ∧
    (node s i).first < (node s i).past ∧ (node s i).past ≤ N+1
  height : ∀ i, Valid K i → (node s i).depth ≤ H
  leaf : ∀ i, Valid N i → (node s i).left = 0 ∧ (node s i).right = 0 ∧
    (node s i).past = (node s i).first+1
  junction : ∀ i, N < i → i ≤ K → Split s K i
  rank : ∀ e, Valid N e → Valid N (leafNode s e).1 ∧
    (node s (leafNode s e).1).first = e
  above : ∀ i, 1 ≤ i → i < K → i < (node s i).parent ∧ (node s i).parent ≤ K
  below : ∀ i, Valid K i → ∀ j, Valid K j → branchAt s i j →
    (node s j).parent = i ∧ (node s j).depth = (node s i).depth+1
  frontier : ∀ i, Valid K i → ∀ x, x ≠ 0 →
    (externalAt s i x ↔ Valid (N+1) x ∧ Boundary s N i x)
  distinct : ∀ i, Valid K i → (node s i).boundaryA = (node s i).boundaryB →
    (node s i).boundaryA = 0

structure Common (s : Store) (K a b p : ℕ) : Prop where
  valid : Valid K p
  left : ancestor s p a
  right : ancestor s p b
  least : ∀ q, Valid K q → ancestor s q a → ancestor s q b → ancestor s q p

structure Prepared (n : ℕ) (rows : Array Tree.Row) (s : Store) (H : ℕ) : Prop where
  graph : Incidence s (2*n+1)
  tree : Layout s (2*n+1) (4*n+1) H
  lca : ∀ a, Valid (4*n+1) a → ∀ b, Valid (4*n+1) b →
    Common s (4*n+1) a b (Cluster.lca s a b).1
  dummy : Valid (2*n+1) (leaf s 0).1
  point : ∀ p < n, Valid (2*n+2) (vertex s p).1
  unused : ∀ p < n, ∀ q < n, (path s (leaf s 0).1 (vertex s p).1 (vertex s q).1).1 = false
  selected : ∀ e, (Tree.row rows e).1 = true → Valid (2*n+1) (leaf s e).1
  position : ∀ e, (Tree.row rows e).1 = true → ∀ p < n, ∀ q < n,
    ((path s (leaf s e).1 (vertex s p).1 (vertex s q).1).1 = true ↔
      Tree.crosses (Tree.row rows e).2 p q)

end GMP.Cluster
