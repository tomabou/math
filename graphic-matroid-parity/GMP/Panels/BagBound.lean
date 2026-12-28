import GMP.Panels.BagClosed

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

namespace Bag

variable {h} (B : h.Bag)

variable {ε : Bool} {Z : Commit.Positions (Row n m)} (Y : (B.view ε).Day Z)

open Scene.Day

theorem central_item {i : Cell k}
    (level : h.altitude (Y.sheet.slot i).group (Y.sheet.slot i).step = k+1) :
    i = .inr () := by
  have e := (Y.pick_level i).symm.trans
    ((h.degree (Y.pick_read i)).trans (h.central_band.mpr level))
  rcases i with ⟨c,u⟩|⟨⟩
  · change u.val + 1 = k+1 at e
    omega
  rfl

theorem fresh_closure (before : ¬B.Closed true J) (after : (B.next Y).Closed true J) :
    (Y.sheet.slot (.inr ())).group = .inl J := by
  have le := B.open_t.mp before
  have ge : k+1 ≤ (B.next Y).height J :=
    Nat.le_of_not_gt (mt (B.next Y).open_t.mpr (not_not_intro after))
  unfold height at le ge
  have peak : B.count (.inl J) < k+1-h.base J.val ∧
      k+1-h.base J.val ≤ (B.next Y).count (.inl J) := by omega
  obtain ⟨i,e,f⟩ := (B.interval Y.relabel.1).mpr peak
  have high : h.altitude (Y.sheet.slot i).group (Y.sheet.slot i).step = k+1 := by
    rw [altitude,e,f,h.peak_birth]
    omega
  rw [← B.central_item Y high,e]

theorem closed_subset :
    (B.next Y).closed true ⊆ insert (Y.sheet.slot (.inr ())).group (B.closed true) := by
  intro g mg
  obtain ⟨J,rfl,active⟩ := (B.next Y).closed_iff.mp mg
  by_cases old : B.Closed true J
  · exact mem_insert_of_mem (B.peak_closed.mpr old)
  exact mem_insert.mpr (.inl (B.fresh_closure Y old active).symm)

theorem bounded_next (bound : B.Bounded ε) : (B.next Y).Bounded ε := by
  cases ε
  · exact (B.next Y).bound_s false
  exact (card_le_card (B.closed_subset Y)).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right bound 1))

end Bag
end GMP.Panels.FrozenChart

