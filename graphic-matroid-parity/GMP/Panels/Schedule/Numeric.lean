import GMP.Panels.Schedule.Erased
import GMP.Capped.Policy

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

/-- The numerical data retained at each board. The auxiliary index
allows the representation to depend on the history of the batch.
The read and advance contracts apply after the charged deletion and
merge loops have produced their actual front. -/
structure Numeric (h : FrozenChart G s t k a) (ε : Bool) {S : Type}
    (D : Dispatch.Service S) where
  X : Type
  valid : h.Bag → X → Prop
  start : X
  ready : valid h.emptyBag start
  catalog : h.Bag → X → Catalog D.directory (numRows n m)
  entry : Staged S
  entryPrice : ℕ
  movePrice : ℕ
  tariff : ℕ
  level : ∀ B x, valid B x → (catalog B x).level = h.rank
  rate : ∀ B x, valid B x → Stack.rate (catalog B x) ≤ tariff
  reads : ∀ B x, valid B x → B.Bounded ε → ∀ u,
    (B.view ε).initial.Refines u → (B.view ε).virtual.Accurate u →
    (B.view ε).Service entry (funds (catalog B x) u entryPrice)
  moves : ∀ B x, valid B x → B.Bounded ε → B.days < Capped.cap n k → ∀ Z (Y : (B.view ε).Day Z),
    Corridor.Paired (k+1) Z → ∃ y, valid (B.next Y) y ∧
      (catalog (B.next Y) y).price = (catalog B x).price ∧
      ∀ v bits, ((B.next Y).view ε).initial.Refines v →
        ((B.next Y).view ε).virtual.Accurate v →
        ((B.next Y).view ε).signals bits →
        Nonempty (Commit.Moves (catalog B x) (catalog (B.next Y) y) v
          (h.book bits) Z (k+1) movePrice)

end GMP.Panels.FrozenChart

