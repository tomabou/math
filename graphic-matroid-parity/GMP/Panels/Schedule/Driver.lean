import GMP.Panels.Schedule.Numeric

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

attribute [local irreducible] charts pack

open Commit

open Colors Dispatch Stack

namespace Numeric

variable {h} {ε : Bool} {S : Type} {D : Dispatch.Service S} (N : h.Numeric ε D)
  (P : h.Calendar)


structure Moment (N : h.Numeric ε D) where
  bag : h.Bag
  index : N.X
  dates : GMP.Panels.Cuts.Dates

structure OK (x : N.Moment) : Prop where
  valid : N.valid x.bag x.index
  bound : x.bag.Bounded ε
  timed : x.bag.InTime ε x.dates

def turn (x : N.Moment) (q : Traces (numRows n m)) (y : N.Moment) :=
  N.OK x ∧ N.OK y ∧ ∃ Z : Positions (Row n m), ∃ Y : (x.bag.view ε).Day Z,
    Corridor.Paired (k+1) Z ∧ q = trace Z (k+1+1) ∧ y.bag = x.bag.next Y

noncomputable def driver : Controller D N.Moment h.Badge (numRows n m) where
  entry := N.entry
  entryPrice := N.entryPrice
  movePrice := N.movePrice
  height := k+1
  levels := h.rank
  tariff := N.tariff
  labels := h.pack.1.2.1
  central := h.central
  owner := h.lists
  order := h.order
  names := h.namesAt
  forest := P.valid.forest
  scheme := P.scheme
  ranks := P.ranks
  dates x := x.dates
  catalog x := N.catalog x.bag x.index
  virtual x := (x.bag.view ε).virtual
  physical x := (x.bag.view ε).physical
  seed x := (x.bag.view ε).initial
  good := N.OK
  stored x := x.bag.files ε
  change := N.turn
  fuel x := Capped.cap n k - x.bag.days
  later := by
    rintro x q y ⟨_,_,Z,Y,_,_,eq⟩
    have gain : y.bag.days = x.bag.days+1 := by rw [eq]; rfl
    omega

end Numeric

end GMP.Panels.FrozenChart

