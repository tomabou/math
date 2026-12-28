import GMP.Panels.FutureCover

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

namespace Forecast

variable {h} {B : h.Bag} (f : B.Forecast D Q)


include f

theorem extra_card :
    Fintype.card (Prior B) + Fintype.card (Extra B Q) = Fintype.card (Slots (h.lengths Q)) := by
  have prefix_card : Fintype.card (Prior B) = Fintype.card (Slots B.count) :=
    Fintype.card_congr B.reg.atSlot
  rw [prefix_card]
  simp only [Extra,Slots,Fintype.card_sigma,Fintype.card_fin,← sum_add_distrib]
  exact sum_congr rfl (fun g _ => Nat.add_sub_of_le (growing f g))

theorem fresh_card :
    Fintype.card (Paid B) + Fintype.card (Fresh B D) = Fintype.card ↥D := by
  change Fintype.card (Paid B) + Fintype.card ↥(D \ B.spent) = Fintype.card ↥D
  rw [show Fintype.card (Paid B) = B.spent.card from B.reg.spent_card.symm,
    Fintype.card_coe,Fintype.card_coe,card_sdiff_of_subset f.retired]
  exact Nat.add_sub_of_le (card_le_card f.retired)

theorem equal_size :
    Fintype.card (Shell.Frame (h.lengths Q) D) = Fintype.card (Combined B Q D) := by
  simp only [Shell.Frame,Combined,UMP.Shell.Chain.V,Fintype.card_sum]
  rw [← extra_card f,← fresh_card f]
  omega

end Forecast
end GMP.Panels.FrozenChart
