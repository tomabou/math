import GMP.Panels.Schedule.VisitSheet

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


/-- The physical decoration at a row. Only a first side of a direct
record carries a pair number, all other entries are sentinels. -/
def tag (r : Row n m) := h.pack.1.2.1[r.val]?.getD m

theorem tag_eq (r : Row n m) :
    h.tag r = GMP.Shell.label h.rawSlots m r.val := by
  have bound : r.val < 2*h.rawSlots.size := by
    rw [h.slot_count]
    exact r.isLt
  rw [tag,h.prepared.rows.tag _ bound]
  rfl

theorem tag_of (read : h.unpack r = some v) :
    h.tag r = if second r = false ∧ h.species v = 1 then (h.slotId v)/2 else m := by
  have pos := (h.unpack_iff.mp read).2
  rw [h.tag_eq,GMP.Shell.label,← pos,h.position_side,h.quotient,h.at_slot,h.record_kind]
  cases second r <;> simp [position,Nat.add_mod]

theorem tag_iff (row : h.allocatedRow r) (u : Fin m) : h.tag r = u.val ↔
    ∃ d : h.Draft, h.unpack r = some (.inr d) ∧ second r = false ∧
      ∃ p : h.Loose, d.group = .inr p ∧ p.val = u := by
  cases read : h.unpack r with
  | none => exact (h.unpack_empty.mp read row).elim
  | some v =>
    rw [h.tag_of read]
    rcases v with z | ⟨J|p,j,q,sound,valid⟩
    · simp [species,u.isLt.ne']
    · cases q <;> simp [species,u.isLt.ne']
    · have small : (2*p.val.val+1)/2 = p.val.val := by omega
      simp only [species,slotId,index,h.direct_index,small]
      by_cases yes : second r = false
      · simp [yes,← Fin.ext_iff]
      · simp [yes,u.isLt.ne']

theorem tag_pos (read : h.unpack r = some (.inr d)) (left : second r = false)
    (grp : d.group = .inr p) :
    r.val = 2*(2*p.val.val+1) := by
  have e := (h.unpack_iff.mp read).2
  rw [left] at e
  rw [← e]
  change 2*h.index d.group d.step d.key = _
  rw [grp,index,h.direct_index]

end GMP.Panels.FrozenChart
