import GMP.Panels.Schedule.FiledName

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


theorem crosses (J : h.Peak) : (B.next Y).Closed ε J ↔ B.Closed ε J ∨
    ∃ j, (B.count (.inl J) < j ∧ j ≤ (B.next Y).count (.inl J)) ∧
      (ε = false ∨ h.base J.val + j = k+1) := by
  have cap := h.start_le (h.peak J)
  have le : B.count (.inl J) ≤ (B.next Y).count (.inl J) := B.count_mono Y.relabel.1 _
  constructor
  · intro closed
    by_cases old : B.Closed ε J
    · exact .inl old
    unfold Closed height at closed old
    right
    by_cases flag : ε = false
    · have no : ¬0 < B.count (.inl J) := fun p => old ⟨p,.inl flag⟩
      have pos := closed.1
      exact ⟨B.count (.inl J)+1,by omega,.inl flag⟩
    have yes := closed.2.resolve_left flag
    have no : ¬ k+1 ≤ h.base J.val + B.count (.inl J) :=
      fun ge => old ⟨by omega,.inr ge⟩
    exact ⟨k+1-h.base J.val,by omega,.inr (by omega)⟩
  rintro (old|⟨j,m,f⟩)
  · exact B.closed_mono Y.relabel.1 old
  exact ⟨by omega,f.imp_right (fun eq => by unfold height; omega)⟩

theorem filed_closed (paired : Corridor.Paired (k+1) Z) (v : B.LedgerOK ε L)
    (bits : Array Bool) (J : h.Peak) :
    (terminal (B.filed Y bits L) (h.topID J)).2.2 = true ↔ (B.next Y).Closed ε J := by
  rw [filed,v.clear.closed,v.closed,B.crosses Y]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨r,mem,hit,close⟩
    obtain ⟨i,e,g,eq⟩ := Y.issued_at paired mem hit
    exact ⟨_,(B.listed_interval Y paired bits J _).mp ⟨r,mem,hit,eq⟩,
      (h.close_iff e g).mp close⟩
  rintro ⟨j,inside,close⟩
  obtain ⟨r,mem,hit,atStep⟩ := (B.listed_interval Y paired bits J j).mpr inside
  obtain ⟨i,e,g,eq⟩ := Y.issued_at paired mem hit
  rw [← atStep,eq] at close
  exact ⟨_,mem,hit,(h.close_iff e g).mpr close⟩

theorem ledger_next (paired : Corridor.Paired (k+1) Z) (v : B.LedgerOK ε L)
    (bits : Array Bool) : (B.next Y).LedgerOK ε (B.filed Y bits L) := by
  refine ⟨(Journal.size ..).trans v.size,B.filed_count Y paired v bits,
    B.filed_name Y paired v bits,B.filed_closed Y paired v bits,?_⟩
  intro i off
  rw [filed,h.untouched off,v.other i off]

end Bag

end GMP.Panels.FrozenChart
