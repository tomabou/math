import GMP.Panels.Schedule.Withdrawn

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

namespace Scene.Day

variable {h} {P : h.Scene} {Z : Positions (Row n m)} (Y : P.Day Z)


include Y

theorem withdrawn_source (paired : Corridor.Paired (k+1) Z) {z : ↥h.roots}
    (read : h.unpack r = some (.inl z)) : h.withdrawn Z r ↔ z.val ∈ Y.sheet.spent := by
  rw [Sheet.spent_iff]
  constructor
  · rintro ⟨u,mem,sm⟩
    obtain rfl : u = r := h.source_single read (show h.same r u from Eq.symm sm)
    obtain ⟨c,e⟩ := Y.entry_source paired mem read
    exact ⟨c,congrArg Subtype.val e⟩
  rintro ⟨c,e⟩
  obtain rfl : Y.sheet.origin c = z := Subtype.ext e
  exact ⟨_,Y.select_source c read,rfl⟩

theorem withdrawn_item (paired : Corridor.Paired (k+1) Z)
    (read : h.unpack r = some (.inr d)) :
    h.withdrawn Z r ↔
      ∃ i, (Y.sheet.slot i).group = d.group ∧ (Y.sheet.slot i).step = d.step := by
  constructor
  · rintro ⟨u,mem,sm⟩
    rcases Y.entry_slot paired mem with ⟨c,rfl⟩|⟨f,hit⟩
    · have eq := h.source_single (Y.source_read c) sm
      rw [eq,Y.source_read] at read
      cases read
    obtain ⟨_,g,j⟩ := h.same_drafts sm hit read
    exact ⟨f,g.symm,j.symm⟩
  rintro ⟨i,g,j⟩
  obtain ⟨u,chosen,sm⟩ := h.aligned_at read g j
  exact ⟨u,Y.select_slot paired i chosen,sm⟩

end Scene.Day

end GMP.Panels.FrozenChart

