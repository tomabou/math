import GMP.Correction.Flight

/-!
# The physical positions on each rectangle

Each day contributes `k+1` cells. A cell contains two upper and
two lower addresses, each followed by two physical labels.
-/

namespace GMP.Axis

open GMP.Panels GMP.Plugs GMP.Cost GMP.Near.Fixed

abbrev Face := ℕ × Units
abbrev Pair := Face × Face
abbrev Cell := Pair × Pair
abbrev Tape := Array Cell

def blank : Face := (0,0,0)
def zero : Cell := ((blank,blank),blank,blank)

theorem scalar : Scalar Bit Cell := by
  have face : Scalar Bit Face := .pair .index (.pair .index .index)
  exact .pair (.pair face face) (.pair face face)

def lookup (z : Tape × ℕ × ℕ × ℕ) : Cell :=
  (z.1[z.2.2.1*z.2.1+z.2.2.2]?).getD zero

def code : Formula Bit lookup := by fixed_formula

def atSide (v : Pair) (β : Fin 2) := if β = 0 then v.1 else v.2

end GMP.Axis

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {J K : h.Peak}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

variable {r₁ r₂ r₃ : Row n m} {ε : Bool} {D₁ : Front (Row n m)}
attribute [local irreducible] pack

open Face.Stair GMP.Refresh GMP.Rays
variable {g : h.Group} {C E : SignalSpace n m} {rank : ℕ → ℕ}

open GMP.Cords GMP.Queries
open GMP.Queries.Tracks (Pairs)
variable {α β : Ticket} {u₁ u₂ : Couple}


open GMP.Queries.Channels
open GMP.Queries.Anchor (Cuts)
variable {Z : Commit.Positions (Row n m)} {B' : h.Bag} {ℓ ℓ' : Tracks.Ledger G}


variable {h} {T : h.Itinerary} {out : Axis.Tape}

def Stamped (h : FrozenChart G s t k a) (b : Bool) (r : Row n m) (f : Axis.Face) :=
  f.1 = r.val ∧ h.Shows f.2 (h.stencil (h.socket b (h.realToken r)))

structure Documented (h : FrozenChart G s t k a) (Z : Positions (Row n m))
    (d : ℕ) (c : Axis.Cell) : Prop where
  top : ∀ β, h.Stamped false (rowOf Z β (d+1)) (Axis.atSide c.1 β)
  bottom : ∀ β, h.Stamped true (rowOf Z β d) (Axis.atSide c.2 β)

namespace Itinerary

structure Recorded (T : h.Itinerary) (t : ℕ) (out : Axis.Tape) : Prop where
  size : out.size = t*(k+1)
  exactAt : ∀ j < t, ∀ d < k+1,
    h.Documented (T.rows j) d (Axis.lookup (out,k+1,j,d))

theorem Recorded.cell (rec : T.Recorded i out) (lt : j < i) (s : d < k+1) :
    out[j*(k+1)+d]? = some (Axis.lookup (out,k+1,j,d)) := by
  have a := Nat.mul_le_mul_right (k+1) lt
  rw [Nat.succ_mul] at a
  have take : j*(k+1)+d < out.size := by rw [rec.size]; omega
  simp [Axis.lookup,take]

end Itinerary
end GMP.Panels.FrozenChart
