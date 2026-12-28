import GMP.Panels.Schedule.Dates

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


open GMP.Panels.Cuts

variable {ε : Bool} {d : Dates}

/-- A closed owner's old date is left untouched. -/
noncomputable def revised (ε : Bool) (d : Dates) : Dates := fun i =>
  if found : ∃ J, i = h.topID J ∧ ¬ B.Closed ε J then B.dueDate found.choose else d i

theorem revised_in_time (ε : Bool) (d : Dates) : B.InTime ε (B.revised ε d) := by
  intro J opn
  let e : ∃ K, h.topID J = h.topID K ∧ ¬B.Closed ε K := ⟨J,rfl,opn⟩
  rw [revised,dite_eq_left e]
  exact congrArg B.dueDate (h.id_inj e.choose_spec.1).symm

theorem revised_ne (diff : d i ≠ B.revised ε d i) :
    ∃ J, i = h.topID J ∧ ¬B.Closed ε J := by
  by_contra off
  rw [revised,dite_eq_right off] at diff
  exact diff rfl

variable {Z : Commit.Positions (Row n m)} (Y : (B.view ε).Day Z)

theorem date_equal (eq : B.count (.inl J) = (B.next Y).count (.inl J)) :
    B.dueDate J = (B.next Y).dueDate J := by
  by_cases zero : B.count (.inl J) = 0
  · rw [B.dueDate_quiet zero,(B.next Y).dueDate_quiet (eq.symm.trans zero)]
  have used := Nat.pos_of_ne_zero zero
  have next := B.head_same Y.relabel.1 eq.symm (B.head used)
  rw [B.dueDate_active used,(B.next Y).dueDate_head next,height,height,eq]

theorem changed_iff (init : B.InTime ε d)
    (diff : d i ≠ (B.next Y).revised ε d i) :
    ∃ J, i = h.topID J ∧ ¬(B.next Y).Closed ε J ∧
      B.count (.inl J) < (B.next Y).count (.inl J) := by
  obtain ⟨J,rfl,opn⟩ := (B.next Y).revised_ne diff
  refine ⟨J,rfl,opn,?_⟩
  have le : B.count (.inl J) ≤ (B.next Y).count (.inl J) := B.count_mono Y.relabel.1 _
  apply lt_of_le_of_ne le
  intro eq
  have old : ¬B.Closed ε J := mt (B.closed_mono Y.relabel.1) opn
  apply diff
  rw [init J old,(B.next Y).revised_in_time ε d J opn,B.date_equal Y eq]

end Bag

end GMP.Panels.FrozenChart

