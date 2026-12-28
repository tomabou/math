import GMP.Time.Search.WirePairs

/-!
# Reading both endpoint shapes of a union in constant time
-/

namespace GMP.Search.Wire.Print

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {m : Canopy.Store}

abbrev Mask := Pattern × ℕ × ℕ
abbrev Mark := ℕ × Mask
abbrev Record := ℕ × ℕ × Chain
abbrev Cuts := (Request × Mark) × Record

def read (x : Canopy.Store × ℕ × ℕ) : Run Record :=
  Cost.bind (Canopy.jump (x.1.2,x.2)) fun i =>
  Cost.bind (Canopy.row (x.1,i)) fun u =>
  Cost.bind (Canopy.row (x.1,x.2.1)) fun v =>
  ret (i,u.2.2.2,u.1,v.1)

theorem read_expr : Expr Bit read := by certify_cost [Canopy.jump_expr,Canopy.row_expr]

def info (a : Site) (i d : ℕ) : Record :=
  (a.tree.path i d,a.tree.base (a.tree.path i d),a.band i d)

def label (a : Site) (m : Canopy.Store) (i d : ℕ) (y : Pattern) (t j : ℕ) : Cuts :=
  ((request a m i,d,y,t,j),info a i d)

def sibling (a : Site) (i j : ℕ) := a.tree.base (a.tree.parent i) + j

namespace Given

variable (g : Given a N K H i m)
include g

theorem read (h : d < a.height) : Print.read (m,i,d) = (info a i d,10) := by
  have q := g.records.powers.jump g.node.2 h
  have r := g.records.row (g.records.closed.path g.node.2 d)
  simp only [Print.read,Cost.bind,q,g.records.row g.node.2,r,ret]
  rfl

theorem room (h : d < a.height) : a.room i d ↔ a.tree.path i d ≠ 0 := by
  rw [Canopy.Tree.path,Ne,g.valid.tiling.proper.last g.node.2]
  exact and_iff_right h |>.trans not_le.symm

theorem sibling (z : a.room i 0) (u : j < 5) :
    a.tree.node (Print.sibling a i j) ∧ a.tree.parent (Print.sibling a i j) =
      a.tree.parent i := by
  have p := g.valid.tiling.proper
  have h := g.valid.above g.node ((g.room z.1).mp z)
  exact p.child h ((p.family _ _ h g.node).mp rfl).1 u

theorem off (z : a.room i 0) (o : Off a.tree i 0 j) :
    ∃ r < 5, Print.sibling a i r = j := by
  have p := g.valid.tiling.proper
  have h := g.valid.above g.node ((g.room z.1).mp z)
  obtain ⟨_,l,u⟩ := (p.family _ _ h o.node).mp o.above
  exact ⟨j - a.tree.base (a.tree.parent i),by omega,Nat.add_sub_of_le l⟩

end Given

end GMP.Search.Wire.Print

