import GMP.Panels.Schedule.Signal
import GMP.Panels.Schedule.Accept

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

variable {B : h.Bag} {ε : Bool} {d : Dates}
  {Z : Positions (Row n m)} {L : Ledger} {bits : Array Bool}
  (Y : (B.view ε).Day Z)

def tally (h : FrozenChart G s t k a) (ε : Bool) (L : Ledger) : Tally := ((ε,L),h.charts.2)

theorem notice_message (h : FrozenChart G s t k a) (r : Row n m)
    (ε : Bool) (L : Ledger) (bits : Array Bool) :
    message (tally h ε L) (h.book bits) r = h.report ε L r := by
  rw [message,h.book_info]
  rfl

theorem notified (paired : Corridor.Paired (k+1) Z)
    (v : (B.next Y).LedgerOK ε L) (init : B.InTime ε d) (bits : Array Bool) :
    ScheduleOK P.scheme (tally h ε L) (h.book bits) d (sequenceOf Z (k+1))
      ((B.next Y).revised ε d) := by
  apply ScheduleOK.targeted
  · intro r mem
    rw [notice_message]
    intro hit
    obtain ⟨J,opn,pos,news⟩ := B.notice Y paired v mem hit
    exact (news.symm ▸ P.accepted Y init opn pos : Consistent P.scheme d
      ((B.next Y).revised ε d) (h.report ε L r)) hit
  intro i diff
  obtain ⟨J,rfl,opn,gain⟩ := B.changed_iff Y init diff
  obtain ⟨r,mem,news⟩ := B.required Y paired v opn gain
  exact ⟨r,mem,by rw [notice_message,news,(B.next Y).revised_in_time ε d J opn]⟩

end Calendar

end GMP.Panels.FrozenChart

