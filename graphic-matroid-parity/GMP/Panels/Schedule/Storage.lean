import GMP.Panels.Schedule.Notified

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


def folder (ε : Bool) (L : Ledger) : Log :=
  (((ε,k+1),L),h.pack.2.2,h.charts.2)

namespace Bag

variable {h} (B : h.Bag)

def files (ε : Bool) (j : Log) (b : Book) :=
  ∃ L bits, j = h.folder ε L ∧ b = h.book bits ∧ B.LedgerOK ε L ∧ (B.view ε).signals bits

variable {ε : Bool} {Z : Positions (Row n m)} (Y : (B.view ε).Day Z)

theorem updated (L : Ledger) (bits : Array Bool) :
    (h.folder ε L).after (h.book bits) (sequenceOf Z (k+1)) =
      h.folder ε (B.filed Y bits L) := rfl

end Bag

theorem replace_bits {b : Book} {bits : Array Bool}
    (layout : b.1 = (h.book bits).1) (siblings : b.2.1 = (h.book bits).2.1) :
    b = h.book b.2.2 := Prod.ext layout (Prod.ext siblings rfl)

namespace Calendar

variable {h} (P : h.Calendar) {ε : Bool} {Z : Positions (Row n m)}
  {B : h.Bag} (Y : (B.view ε).Day Z) {L : Ledger} {d : GMP.Panels.Cuts.Dates}

theorem booking (paired : Corridor.Paired (k+1) Z) (v : B.LedgerOK ε L)
    (init : B.InTime ε d) (bits : Array Bool) :
    GMP.Panels.Cuts.ScheduleOK P.scheme
      ((h.folder ε L).after (h.book bits) (sequenceOf Z (k+1))).tally
      (h.book bits) d (sequenceOf Z (k+1)) ((B.next Y).revised ε d) :=
  P.notified Y paired (B.ledger_next Y paired v bits) init bits

end Calendar

end GMP.Panels.FrozenChart

