import GMP.Hinge.Quad
import GMP.Cords.Meeting

/-!
# Positions read from the numerical store
-/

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

variable {J K : h.Peak} {p : h.Loose}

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

def quad (S : Plugs.Store) (b : Bool) (r : Row n m) : Four.Quad ℕ :=
  let p := Bag.body h S b r
  ⟨p.1.1,p.1.2,p.2.1,p.2.2⟩

theorem list_reduced (S : Plugs.Store) (b : Bool) (r : Row n m)
    (eq : (h.ticketList S b r).1.2 = (h.ticketList S b r).2.2) :
    (h.ticketList S b r).1.2 = 0 := by
  unfold ticketList Cords.issue Cords.sign at eq ⊢
  split
  · rfl
  next d =>
    rw [ite_eq_right d] at eq
    exact (d eq).elim

theorem unit_nil : (unitOf 0 : SignalSpace n m) = 0 := by
  funext x
  exact unitOf_zero _

theorem unit_num (x : Node n m) : (unitOf (num x) : SignalSpace n m) = atom x := by
  funext u
  exact unitOf_name _ _

namespace Bag

variable {h} (B : h.Bag)

theorem end_slot (lbl : B.Labels α) (side : α.1 = false) :
    B.EndSlot (Cords.span (n,α)).1 (Cords.span (n,α)).2 (unitOf α.2) := by
  rcases lbl.correct with nil|⟨x,eq,g,tree⟩
  · simp only [Cords.span,nil,ite_true,unit_nil]
    exact .empty
  simp only [Cords.span,Rays.endpoints,← eq,ite_eq_right (Names.positive x).ne',unit_num]
  exact .used x g (tree.trans side)

theorem row_quad (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (live : B.sense false r) (b : Bool) (shape : b = false → 0 < h.rank r)
    (odd : h.rank r % 2 ≠ 0) :
    B.RowQuad (h.stencil (h.socket b (h.token r))) (h.quad S b r) := by
  have y := B.admit_list lib stored live b shape
  have sides := h.list_side S b r
  rw [decide_eq_false odd] at sides
  refine ⟨⟨_,_,B.end_slot y.left sides.1,B.end_slot y.right sides.2,y.value,?_⟩⟩
  intro eq
  rcases y.left.correct with nil|⟨x,ax,_⟩
  · rw [nil,unit_nil]
  rcases y.right.correct with nil|⟨z,az,_⟩
  · exact eq.trans (by rw [nil,unit_nil])
  rw [← ax,← az,unit_num,unit_num] at eq
  have e := h.list_reduced S b r (ax.symm.trans ((congrArg num (atom_distinct eq)).trans az))
  rw [e,unit_nil]

end Bag
end GMP.Panels.FrozenChart

