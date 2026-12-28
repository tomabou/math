import GMP.Time.Search.WireSheet

/-!
# Single record constructors for gate addresses and arcs
-/

namespace GMP.Search.Wire.Print

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {m : Canopy.Store}

abbrev Port := (ℕ × ℕ) × Bool × TypeId × ℕ
abbrev Gate := (ℕ × ℕ) × Bool × Pattern × ℕ
abbrev Gap := (ℕ × ℕ) × ℕ × Pattern × ℕ

def post (x : Bool × ℕ) : Run Raw :=
  ret ((0,x.2,0),x.1,(((0,0,0,0),0),(0,0)),0)

def port (x : Port) : Run Raw :=
  ret ((x.1.1,x.1.2,1),x.2.1,(((0,0,0,0),0),x.2.2.1),x.2.2.2)

def gate (x : Gate) : Run Raw :=
  ret ((x.1.1,x.1.2,2),x.2.1,(x.2.2.1,(0,0)),x.2.2.2)

def span (x : Gap) : Run Raw :=
  Cost.bind (Cost.add x.2.1 3) fun n =>
  ret ((x.1.1,x.1.2,n),true,(x.2.2.1,(0,0)),x.2.2.2)

def emit (x : Raw × Raw) : Run Lane := ret (true,x)
def blank (_ : Unit) : Run Lane := ret skip

theorem post_expr : Expr Bit post := by certify_cost
theorem port_expr : Expr Bit port := by certify_cost
theorem gate_expr : Expr Bit gate := by certify_cost
theorem span_expr : Expr Bit span := by certify_cost
theorem emit_expr : Expr Bit emit := by certify_cost
theorem blank_expr : Expr Bit blank := .value lane_scalar (.lit lane_scalar skip)

theorem post_eq (b : Bool) (x : ℕ) :
    post (b,x) = ((Pin.pole b x).raw,0) := rfl

theorem port_eq (i j : ℕ) (r : Bool) (k : TypeId) (z : ℕ) :
    port ((i,j),r,k,z) = ((Pin.port i j r k z).raw,0) := rfl

theorem gate_eq (i j : ℕ) (r : Bool) (y : Pattern) (z : ℕ) :
    gate ((i,j),r,y,z) = ((Pin.gate i j r y z).raw,0) := rfl

theorem span_eq (i j d : ℕ) (y : Pattern) (z : ℕ) :
    span ((i,j),d,y,z) = ((Pin.span i j d y z).raw,2) := rfl

theorem emit_eq (u v : Pin) :
    emit (u.raw,v.raw) = (arrow u v,0) := rfl

theorem blank_eq : blank () = (skip,0) := rfl

abbrev Source := (Store × Canopy.Store) × Film
abbrev Request := Source × ℕ

def request (a : Site) (m : Canopy.Store) (i : ℕ) : Request :=
  (((a.board,m),a.film),i)

structure Given (a : Site) (N K H i : ℕ) (m : Canopy.Store) : Prop where
  valid : a.Valid N K H
  node : a.tree.node i
  positive : 0 < a.base
  records : Canopy.Records a.tree a.height m

end GMP.Search.Wire.Print

