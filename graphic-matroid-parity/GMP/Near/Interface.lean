import GMP.Cluster.Setup

/-!
# Static two-coordinate partitions for near batches

One source contains all rectangles of one orientation. A row name
is its zero-based array index. Rectangles are numbered from zero.
Ranks, vertices and union nodes are numbered from one, reserving
node zero for a missing child.

A reply covers every row of the requested rectangle. Every row
reachable from an ordinary reply has the specified raw bit. A small
reply goes directly to its own list, whose exact length is bounded
even counting repeated physical registrations.
-/

namespace GMP.Near

open GMP.Cost GMP.Cluster GMP.Queries.Digit GMP.Reduction.ArrayCode

/-- Rectangle, two leaf ranks and a fixed number of vertex pairs.
Unused ranks and unused endpoints may all be set to 1. -/
abbrev Row (k : ℕ) := ℕ × ℕ × ℕ × Pairs k

/-- Original vertex count n, rectangle count R, jump base D,
sampling period G, prepared cluster store and the row array. -/
abbrev Source (k : ℕ) := (ℕ × ℕ × ℕ × ℕ) × Store × Array (Row k)

def width (n : ℕ) := Time.width n+1

def zeros : (k : ℕ) → Pairs k
  | 0 => ()
  | k+1 => ((1,1),zeros k)

def blank (k : ℕ) : Row k := (0,1,1,zeros k)

variable {k : ℕ}

def row (s : Source k) (i : ℕ) := s.2.2[i]?.getD (blank k)

def Legal (n R : ℕ) (x : Row k) :=
  x.1 < R ∧ Valid (2*n+1) x.2.1 ∧ Valid (2*n+1) x.2.2.1 ∧
    ∀ p ∈ Tuple.list k x.2.2.2, Valid (2*n+2) p.1 ∧ Valid (2*n+2) p.2

def evaluate (s : Store) (p : Pairs k) (e : ℕ) := Tuple.sum (onPair s e) k p

def two (s : Store) (points paths : Row k) :=
  evaluate s paths.2.2.2 points.2.1 + evaluate s paths.2.2.2 points.2.2.1

/-- True means points on rows. False reverses the orientation. -/
def alpha (forward : Bool) (s : Store) (x y : Row k) : Bit :=
  if forward then two s x y else two s y x

structure Ready (s : Source k) : Prop where
  chart : ∃ a, Prepared s.1.1 a s.2.1 (Rake.rounds s.1.1)
  base : 2 ≤ s.1.2.2.1
  height : Rake.rounds s.1.1 ≤ s.1.2.2.1 ^ 36
  positive : 1 ≤ s.1.2.2.2
  rows : ∀ i < s.2.2.size, Legal s.1.1 s.1.2.1 (row s i)

/-- Binary adjacency rows, small-list flags and (node,row) registrations.
Both node-indexed arrays include slot zero. -/
abbrev Graph := Array (ℕ × ℕ) × Array Bool × Array (ℕ × ℕ)

def count (g : Graph) := g.1.size-1

def children (g : Graph) (u : ℕ) := g.1[u]?.getD (0,0)

def small (g : Graph) (u : ℕ) := g.2.1[u]?.getD false

def registration (g : Graph) (i : ℕ) := g.2.2[i]?.getD (0,0)

def length (g : Graph) (u : ℕ) :=
  ((Finset.range g.2.2.size).filter fun i => (registration g i).1 = u).card

def arc (g : Graph) (u v : ℕ) :=
  v ≠ 0 ∧ (v = (children g u).1 ∨ v = (children g u).2)

def reaches (g : Graph) := Relation.ReflTransGen (arc g)

def member (g : Graph) (v i : ℕ) := ∃ j < g.2.2.size, registration g j = (v,i)

def contains (g : Graph) (u i : ℕ) := ∃ v, reaches g u v ∧ member g v i

structure Layout (g : Graph) (M h b : ℕ) : Prop where
  size : g.1.size = count g+1
  flags : g.2.1.size = g.1.size
  null : children g 0 = (0,0)
  indices : ∀ i < g.2.2.size, Valid (count g) (registration g i).1 ∧
    (registration g i).2 < M
  direct : ∀ u, Valid (count g) u → small g u = true →
    children g u = (0,0) ∧ length g u ≤ b
  targets : ∀ u, Valid (count g) u → ∀ v, arc g u v →
    Valid (count g) v ∧ small g v = false
  height : ∃ d : ℕ → ℕ, (∀ u, Valid (count g) u → d u ≤ h) ∧
    ∀ u, Valid (count g) u → ∀ v, arc g u v → d v < d u

abbrev Reply := Array (ℕ × Bool)

def issued (a : Reply) (u : ℕ) (b : Bool) := (u,b) ∈ a.toList

structure Answer (forward : Bool) (s : Source k) (g : Graph) (q : Row k) (a : Reply) : Prop where
  valid : ∀ u b, issued a u b → Valid (count g) u
  covers : ∀ i < s.2.2.size, (row s i).1 = q.1 →
    ∃ u b, issued a u b ∧ contains g u i
  sound : ∀ u b, issued a u b → ∀ i, contains g u i →
    i < s.2.2.size ∧ (row s i).1 = q.1 ∧
      (small g u = false → alpha forward s.2.1 (row s i) q = flag (b = true))

structure Method (k : ℕ) where
  State : Type
  build : Source k → Run (Graph × State)
  ask : (Source k × State) × Row k → Run Reply
  checkedBuild : Checked Bit (fun x => keep x (build x))
  checkedAsk : Checked Bit (fun z => keep z (ask z))

structure Correct (forward : Bool) (p : Method k) (C : ℕ) : Prop where
  positive : 0 < C
  result : ∀ s : Source k, Ready s →
    let n := s.1.1
    let R := s.1.2.1
    let D := s.1.2.2.1
    let G := s.1.2.2.2
    let M := s.2.2.size
    let z := p.build s
    let g := z.1.1
    Layout g M (C*width n) (C*G) ∧
    count g ≤ C*(R+M*width n/G+1)*D^2 ∧
    g.2.2.size ≤ C*M*width n ∧
    z.2 ≤ C*(n+M*width n+count g+R+1) ∧
    ∀ q : Row k, Legal n R q →
      let a := p.ask ((s,z.1.2),q)
      Answer forward s g q a.1 ∧ a.1.size ≤ C*width n ∧ a.2 ≤ C*width n

end GMP.Near
