import GMP.Time.Search.VectorsFill

/-!
# Records carried by an occurrence of an active terminal
-/

namespace GMP.Search.Wire

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

variable {s : GMP.Cluster.Store} {p : Atlas.Tree} {K N H i j e : ℕ}

/-- Terminal number, order key, level, insertion time. -/
abbrev Stamp := ℕ × ℕ × ℕ × ℕ

/-- One occurrence of a point or path, with padding in inactive fields. -/
abbrev Piece := Stamp × Bool × (TypeId × ℕ) × Pattern × Ink

theorem piece_scalar : Scalar Bit Piece := by repeat' constructor

namespace Piece

open Vectors

def id (u : Piece) := u.1.1
def key (u : Piece) := u.1.2.1
def level (u : Piece) := u.1.2.2.1
def time (u : Piece) := u.1.2.2.2
def src (u : Piece) := u.2.1
def col (u : Piece) := u.2.2.1.1
def rank (u : Piece) := u.2.2.1.2
def row (u : Piece) := u.2.2.2.1
def path (u : Piece) := u.2.2.2.2

def tokens (u : Piece) (s : Store) : Four :=
  if u.src then (u.rank,u.rank,u.rank,u.rank) else marks s u.path

structure Valid (a : Site) (N : ℕ) (u : Piece) : Prop where
  col : a.col u.col
  site : a.row u.row
  rank : GMP.Cluster.Valid N u.rank
  ink : validInk N u.path

def meets (a : Site) (u w : Piece) :=
  u.src = true ∧ w.src = false ∧ a.matched w.path w.row u.rank u.col

def fresh (birth : ℕ) (u w : Piece) := ¬(u.time < birth ∧ w.time < birth)

def edge (a : Site) (i : ℕ) (u w : Piece) :=
  meets a u w ∧ fresh (a.tree.birth i) u w

def age (birth : ℕ) (u : Piece) := if u.time < birth then 1 else 0

def sample (s : Store) (a : Film) (birth : ℕ) (u : Piece) : Mini.Sample :=
  let t := masks a u.row
  let c := if u.src then 2^number a.1.1 u.col else 0
  let b := if u.src then (0,0) else t
  ((cut s u.rank,u.path),(c,b.1,b.2,age birth u),u.key,u.level)

def copy (a : Site) (i : ℕ) (u : Piece) := sample a.board a.film (a.tree.birth i) u

theorem key_copy (a : Site) (i : ℕ) (u : Piece) : Mini.key (copy a i u) = u.key := rfl
theorem level_copy (a : Site) (i : ℕ) (u : Piece) : Mini.level (copy a i u) = u.level := rfl

end Piece

end GMP.Search.Wire

