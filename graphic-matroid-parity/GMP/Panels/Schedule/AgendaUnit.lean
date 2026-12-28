import GMP.Panels.Schedule.AgendaLive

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


theorem ids_at (valid : h.present (.inl J) j) (sc : h.scanned J j x) :
    ids (P.ranks (h.stamp x)) =
      {h.loc (.inl J) j false (some x),h.loc (.inl J) j true (some x)} := by
  have on : Inverse.active h.units (num x) := by
    change (h.firstMeta x).kind = 3
    rw [h.first_meta,h.scanned_slot valid sc]
    rw [record,h.shell_record]
    exact (ordered_props _ _ _ _ _ _ _ _).2.2.1
  have lt : num x < h.units.2.size := by
    dsimp only [units]
    rw [h.raw_size]
    exact GMP.Search.Names.bound x
  obtain ⟨i,r,e,u,v⟩ := P.names.exact _ lt on
  dsimp only [units] at e
  rw [rank_eq _ h.charts] at e
  have copy : h.copy (.inl J) j (some x) := sc
  have left : h.loc (.inl J) j false (some x) = i := by
    apply Fin.ext
    rw [h.loc_value valid copy,u]
    rfl
  have right : h.loc (.inl J) j true (some x) = r := by
    apply Fin.ext
    rw [h.loc_value valid copy,v]
    rfl
  rw [left,right,stamp,e,ids]

theorem ids_from (active : r ∈ ids (P.ranks i)) :
    ∃ J j x b, h.present (.inl J) j ∧ h.scanned J j x ∧
      i = h.stamp x ∧ r = h.loc (.inl J) j b (some x) := by
  cases eq : P.ranks i with
  | none => simp [eq,ids] at active
  | some p =>
    obtain ⟨raw,lt,on,u,_⟩ := P.names.only _ _ _ eq
    obtain ⟨x,rfl,J,j,valid,sc⟩ := h.unit_code lt on
    dsimp only [units] at u
    rw [rank_eq _ h.charts] at u
    have e : i = h.stamp x := u.symm
    rw [e,P.ids_at valid sc,mem_insert,mem_singleton] at active
    exact active.elim (fun z => ⟨J,j,x,false,valid,sc,e,z⟩) (fun z => ⟨J,j,x,true,valid,sc,e,z⟩)

end Calendar

end GMP.Panels.FrozenChart
