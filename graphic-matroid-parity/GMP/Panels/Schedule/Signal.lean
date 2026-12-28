import GMP.Panels.Schedule.Transmission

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


theorem notice (paired : Corridor.Paired (k+1) Z)
    (v : (B.next Y).LedgerOK ε L)
    (mem : r ∈ sequenceOf Z (k+1))
    (hit : (h.report ε L r).1 = true) :
    ∃ J, ¬ (B.next Y).Closed ε J ∧ 0 < (B.next Y).count (.inl J) ∧
      h.report ε L r = (true,h.topID J,(B.next Y).dueDate J) := by
  obtain ⟨_,kind,off,eq⟩ := h.report_on.mp hit
  obtain ⟨J,own,id⟩ := h.shell_owner (r := r) kind.ge
  rw [id] at off eq
  have opn : ¬(B.next Y).Closed ε J := fun c => Bool.false_ne_true (off.symm.trans
    ((v.closed J).mpr c))
  obtain ⟨d,read,group⟩ := own
  obtain ⟨i,rfl⟩ := Y.entry_item paired mem read
  have used := (Y.sheet.slot i).live.2.1.trans_le (B.slot_upper Y.relabel.1 i)
  rw [group] at used
  exact ⟨J,opn,used,(B.next Y).report_at v used opn (eq.symm.trans (v.name J used))⟩

theorem required (paired : Corridor.Paired (k+1) Z)
    (v : (B.next Y).LedgerOK ε L)
    (opn : ¬(B.next Y).Closed ε J)
    (gain : B.count (.inl J) < (B.next Y).count (.inl J)) :
    ∃ r ∈ sequenceOf Z (k+1), h.report ε L r = (true,h.topID J,(B.next Y).dueDate J) := by
  have used : 0 < (B.next Y).count (.inl J) := (Nat.zero_le _).trans_lt gain
  obtain ⟨i,g,key,step⟩ := B.new_head Y.relabel.1 gain
  let r := h.position (.inr (Y.sheet.slot i)) false
  have read : h.unpack r = some (.inr (Y.sheet.slot i)) := h.first_read _
  have e : r.val = 2*num ((B.next Y).anchor J used) := by
    change 2*h.slotId (.inr (Y.sheet.slot i)) + 0 = _
    rw [Nat.add_zero,slotId,g,key,index]
    rfl
  exact ⟨r,Y.select_slot paired i read,(B.next Y).report_at v used opn e⟩

end Bag

end GMP.Panels.FrozenChart

