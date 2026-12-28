import GMP.Panels.Schedule.FiledClose
import GMP.Panels.Schedule.Retained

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

namespace Bag

variable {h} (B : h.Bag)

variable {ε : Bool} {Z : Commit.Positions (Row n m)} (Y : (B.view ε).Day Z)

open Scene.Day

open Commit

variable {L : Ledger} {bits : Array Bool}


theorem admitted_owner (v : B.LedgerOK ε L) (i : ℕ) (shut : (terminal L i).2.2 = true) :
    ∃ J, i = h.topID J ∧ B.Closed ε J := by
  by_cases own : ∃ J, i = h.topID J
  · obtain ⟨J,rfl⟩ := own
    exact ⟨J,rfl,(v.closed J).mp shut⟩
  rw [v.other _ (not_exists.mp own)] at shut
  cases shut

theorem released_iff (paired : Corridor.Paired (k+1) Z) (v : B.LedgerOK ε L)
    (bits : Array Bool) (on : B.sense ε r) :
    (∃ i, (terminal L i).2.2 = false ∧ (terminal (B.filed Y bits L) i).2.2 = true ∧
       r ∈ Commit.covers h.lists i) ↔ (B.next Y).cutOff ε r := by
  have logged := B.ledger_next Y paired v bits
  constructor
  · rintro ⟨i,_,shut,mem⟩
    obtain ⟨J,rfl,closed⟩ := (B.next Y).admitted_owner logged i shut
    exact ⟨J,(h.owner_iff_belongs (B.known on)).mp mem,closed⟩
  rintro ⟨J,mem,closed⟩
  refine ⟨h.topID J,?_,(logged.closed J).mpr closed,(h.owner_iff_belongs (B.known on)).mpr mem⟩
  exact Bool.eq_false_iff.mpr fun shut =>
    B.cutOff_before on ⟨J,mem,(v.closed J).mp shut⟩

theorem retained_iff (paired : Corridor.Paired (k+1) Z) (v : B.LedgerOK ε L)
    (bits : Array Bool) (on : B.sense ε r) :
    (B.next Y).retained ε r ↔
      r ∉ exclusions (h.book bits) (ε,k+1) h.lists h.order L (sequenceOf Z (k+1)) := by
  rw [B.remains Y paired on,v.clear.exits,not_or,← B.released_iff Y paired v bits on]
  apply and_congr_left'
  apply not_congr
  exact exists_congr fun x => and_congr_right fun _ => (h.zone_iff (bits := bits)).symm

end Bag

end GMP.Panels.FrozenChart

