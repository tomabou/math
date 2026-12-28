import GMP.Time.Search.AtlasTravel

/-!
# A fixed-arity encoding of relay vertices
-/

namespace GMP.Search.Wire

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

variable {s : GMP.Cluster.Store} {p : Atlas.Tree} {K N H i j e : ℕ}

/-- Conceptual pin names. An address identifies either an original
terminal or one relay in a group indexed by site and history node. -/
inductive Pin where
  | pole (src : Bool) (x : ℕ)
  | port (i j : ℕ) (right : Bool) (k : TypeId) (z : ℕ)
  | gate (i j : ℕ) (right : Bool) (y : Pattern) (r : ℕ)
  | span (i j d : ℕ) (y : Pattern) (r : ℕ)

abbrev Header := ℕ × ℕ × ℕ
abbrev Payload := Bool × (Pattern × TypeId) × ℕ
abbrev Raw := Header × Payload
abbrev Lane := Bool × Raw × Raw

def dark : Pattern := ((0,0,0,0),0)
def null : TypeId := (0,0)

def Pin.raw : Pin → Raw
  | .pole src x => ((0,x,0),src,(dark,null),0)
  | .port i j r k z => ((i,j,1),r,(dark,k),z)
  | .gate i j r y t => ((i,j,2),r,(y,null),t)
  | .span i j d y t => ((i,j,d+3),true,(y,null),t)

def arrow (u v : Pin) : Lane := (true,u.raw,v.raw)
def skip : Lane := (false,(Pin.pole false 0).raw,(Pin.pole false 0).raw)

def has (r : Lane) (u v : Pin) := r = arrow u v

theorem raw_scalar : Scalar Bit Raw := by repeat' constructor
theorem lane_scalar : Scalar Bit Lane := .pair .bit (.pair raw_scalar raw_scalar)

theorem Pin.injective : Function.Injective raw := by
  intro u v e
  cases u <;> cases v <;> simp_all [raw]

theorem arrow_iff {a b u v : Pin} :
    arrow a b = arrow u v ↔ a = u ∧ b = v := by
  simp [arrow,Pin.injective.eq_iff]

/-- The two sides of the network meet in one direction only. -/
def left : Pin → Bool
  | .pole src _ => src
  | .port _ _ r _ _ | .gate _ _ r _ _ => !r
  | .span .. => false

def group : Pin → ℕ × ℕ
  | .pole _ x => (0,x)
  | .port i j .. | .gate i j .. | .span i j .. => (i,j)

def terminal : Pin → Prop
  | .pole .. => True
  | _ => False

end GMP.Search.Wire

