import GMP.Time.Search.WireTest

/-!
# The permanent incidences of a gate table
-/

namespace GMP.Search.Wire

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

variable {s : GMP.Cluster.Store} {p : Atlas.Tree} {K N H i j e : ℕ}

open Atlas
attribute [local irreducible] roll slice bisect tag

structure Site where
  board : Store
  tree : Atlas.Tree
  film : Film
  height : ℕ

namespace Site

variable (a : Site)

def site := a.film.2
def base := a.film.1.1
def row (y : Pattern) := rowIndex.valid a.base y
def col (k : TypeId) := colIndex.valid a.base k
def place (j : ℕ) := a.tree.shape j
def band (j d : ℕ) := block a.tree j d
def room (j d : ℕ) := d < a.height ∧ 2^d < a.tree.depth j

def kind (i z : ℕ) := (roll (((a.board,a.place i),a.place (a.tree.parent i)),z)).1
def directTag (i f : ℕ) := (tag ((a.board,a.place i),f)).1
def pick (i j r : ℕ) := (slice (((a.board,a.place j),a.band i 0),r)).1
def cut (i j d r : ℕ) := (bisect (((a.board,a.band j d),a.band i (d+1)),r)).1

def hit (y : Pattern) (k : TypeId) (z r : ℕ) :=
  acceptsAt a.film y k (value (readBit (z,r)))

/-- Static links are indexed by the history row at which they are
created. The inputs to a span already exist when it is created. -/
inductive Static (i : ℕ) : Pin → Pin → Prop where
  | link {k z} : a.col k → z < 32 →
      Static i (.port a.site i false k z) (.port a.site i true k z)
  | rise {k z} : a.col k → z < 32 → a.tree.parent i ≠ 0 →
      Static i (.port a.site i false k z)
        (.port a.site (a.tree.parent i) false k (a.kind i z))
  | select {w y k z t} : a.row y → a.col k → z < 32 → t < 34 → a.hit y k z t →
      Static i (.port a.site i w k z) (.gate a.site i w y t)
  | one {j y t} : a.room i 0 → a.row y → t < 1024 → Off a.tree i 0 j →
      Static i (.gate a.site j true y (a.pick i j t)) (.span a.site i 0 y t)
  | low {d y t} : a.room i (d+1) → a.row y → t < 1024 →
      Static i (.span a.site i d y (a.cut i i d t)) (.span a.site i (d+1) y t)
  | high {d y t} : a.room i (d+1) → a.row y → t < 1024 →
      Static i (.span a.site (a.tree.path i d) d y (a.cut i (a.tree.path i d) d t))
        (.span a.site i (d+1) y t)

def fixed (u v : Pin) := ∃ i, a.tree.node i ∧ a.Static i u v

end Site

end GMP.Search.Wire

