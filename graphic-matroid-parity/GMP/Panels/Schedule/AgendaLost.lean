import GMP.Panels.Schedule.AgendaUnit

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


variable {L R : Links}

theorem lost_unit (hit : r ∈ lost P.ranks L R) (on : h.allocatedRow r) :
    ∃ J j x, ∃ l : h.present (.inl J) j, ∃ sc : h.scanned J j x,
      h.unpack r = some (.inr ⟨.inl J,j,some x,l,sc⟩) ∧ h.stamp x ∈ deleted L R := by
  obtain ⟨i,del,mem⟩ := mem_biUnion.mp hit
  obtain ⟨J,j,x,b,l,sc,rfl,eq⟩ := P.ids_from mem
  let d : h.Draft := ⟨.inl J,j,some x,l,sc⟩
  have e : r = h.position (.inr d) b := eq.trans (h.loc_eq d b)
  obtain ⟨v,ok,addr⟩ := h.row_cover on
  obtain ⟨rfl,rfl⟩ := h.position_inj (addr.trans e)
  exact ⟨J,j,x,l,sc,h.unpack_iff.mpr ⟨ok,addr⟩,del⟩

theorem lose_unit (l : h.present (.inl J) j) (sc : h.scanned J j x)
    (read : h.unpack r = some (.inr ⟨.inl J,j,some x,l,sc⟩)) (del : h.stamp x ∈ deleted L R) :
    r ∈ lost P.ranks L R := by
  refine mem_biUnion.mpr ⟨h.stamp x,del,?_⟩
  rw [P.ids_at l sc,mem_insert,mem_singleton]
  have e : h.loc (.inl J) j (second r) (some x) = r := h.at_loc read
  cases side : second r <;> rw [side] at e
  · exact .inl e.symm
  exact .inr e.symm

end Calendar

end GMP.Panels.FrozenChart

