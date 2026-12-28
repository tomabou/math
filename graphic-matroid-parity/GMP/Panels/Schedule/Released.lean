import GMP.Panels.Schedule.Storage
import GMP.Panels.Schedule.Release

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

open Ancestry

open GMP.Panels.Cuts

attribute [local irreducible] charts pack

namespace Calendar

variable {h} (P : h.Calendar)

open Commit

variable {ε : Bool} {Z : Positions (Row n m)} {B : h.Bag} (Y : (B.view ε).Day Z)
  {L : Ledger} {bits : Array Bool} {d : Dates} {t₀ t₁ : Timing} {U V : Finset ℕ}


theorem unbarred (paired : Corridor.Paired (k+1) Z) (v : B.LedgerOK ε L)
    (init : B.InTime ε d) (bits : Array Bool)
    (earlier : Timing.Present P.scheme P.ranks d U t₀)
    (later : Timing.Present P.scheme P.ranks ((B.next Y).revised ε d) V t₁)
    (on : B.sense ε r) :
    (B.next Y).sense ε r ↔
      r ∉ barred h.lists h.order P.ranks (h.folder ε L) (h.book bits)
        (sequenceOf Z (k+1)) t₀ t₁ := by
  rw [P.after init ((B.next Y).revised_in_time ε d) earlier.live later.live earlier.linked on,
    B.retained_iff Y paired v bits on,barred,mem_union,not_or]
  rfl

theorem refresh (paired : Corridor.Paired (k+1) Z) (v : B.LedgerOK ε L)
    (init : B.InTime ε d) (fit : (B.view ε).signals bits)
    (earlier : Timing.Present P.scheme P.ranks d U t₀)
    (later : Timing.Present P.scheme P.ranks ((B.next Y).revised ε d) V t₁)
    (c : Book) (layout : c.1 = (h.book bits).1) (siblings : c.2.1 = (h.book bits).2.1)
    (access : ∀ x : Row n m, Commit.allowed c.2 x.val = true ↔
      Commit.allowed (h.book bits).2 x.val = true ∧
      x ∉ barred h.lists h.order P.ranks (h.folder ε L) (h.book bits)
        (sequenceOf Z (k+1)) t₀ t₁) :
    (B.next Y).files ε ((h.folder ε L).after (h.book bits) (sequenceOf Z (k+1))) c := by
  have eq := h.replace_bits layout siblings
  refine ⟨_,_,B.updated Y L bits,eq,B.ledger_next Y paired v bits,?_⟩
  intro r
  rw [← eq,access,fit]
  constructor
  · rintro ⟨on,yes⟩
    exact (P.unbarred Y paired v init bits earlier later on).mpr yes
  intro next
  have old := B.next_live Y next
  exact ⟨old,(P.unbarred Y paired v init bits earlier later old).mp next⟩

end Calendar

end GMP.Panels.FrozenChart

