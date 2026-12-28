import GMP.Panels.Schedule.OwnerName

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


theorem name_primary (r : Row n m) :
    firstName r.val < h.pack.1.1.size ∧ firstName r.val % 2 = 0 := by
  rw [h.row_count]
  have lim := r.isLt
  unfold firstName
  omega

theorem shell_owner (high : 3 ≤ (h.word r).kind) :
    ∃ J, h.belongs J r ∧ (h.word r).shell = h.topID J := by
  obtain ⟨J,j,same⟩ := h.shell_at high
  refine ⟨J,?_,(h.shell_at_info same).2.1⟩
  obtain ⟨q,valid,eq,t⟩ := same
  exact ⟨_,(congrArg h.unpack eq).symm.trans (h.loc_read t valid),rfl⟩

theorem owner_iff_belongs (on : h.allocatedRow r) :
    r ∈ Commit.covers h.lists (h.topID J) ↔ h.belongs J r := by
  rw [h.owner_iff_name,GMP.Shell.Closures.members,List.mem_filter,List.mem_range,
    and_iff_right (h.name_primary r).1,GMP.Shell.Closures.eligible]
  simp only [decide_eq_true_eq,(h.name_primary r).2,h.name_info on,true_and]
  constructor
  · rintro ⟨e,eq⟩
    obtain ⟨K,own,top⟩ := h.shell_owner (r := r) (by omega)
    exact h.id_inj (top.symm.trans eq) ▸ own
  rintro ⟨⟨g,j,q,l,m⟩,read,eq⟩
  change g = .inl J at eq
  subst g
  refine ⟨?_,(h.shell_info l m read).2.1⟩
  rw [h.word_of read,h.record_kind]
  cases q <;> simp [species]

end GMP.Panels.FrozenChart

