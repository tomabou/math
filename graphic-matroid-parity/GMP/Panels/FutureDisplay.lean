import GMP.Panels.FutureParity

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


noncomputable def addition (h : FrozenChart G s t k a) (Q : UMP.Selection m)
    (g : h.Group) (d : ℕ) : SignalSpace n m :=
  if d = h.lengths Q g then h.last g (part h.group Q g) else 0

noncomputable def display (B : h.Bag) (Q : UMP.Selection m) :
    Shell.Display (h.lengths Q) (SignalSpace n m) :=
  fun i => if e : i.2.val < B.count i.1 then B.reg.display ⟨i.1,⟨i.2.val,e⟩⟩
    else addition h Q i.1 (i.2.val+1)

include f

theorem part_sub (g : h.Group) : part h.group B.proposal g ⊆ part h.group Q g :=
  Finset.inter_subset_inter f.keep Subset.rfl

theorem growing (g : h.Group) : B.count g ≤ h.lengths Q g := by
  rw [B.count_at]
  exact card_le_card (part_sub f g)

theorem final : Shell.Terminal h.group h.last Q (display B Q) := by
  intro i hi
  rw [display]
  split
  · next e =>
      have count : i.2.val+1 = B.count i.1 := by have := growing f i.1; omega
      have eq : part h.group B.proposal i.1 = part h.group Q i.1 := by
        apply eq_of_subset_of_card_le (part_sub f i.1)
        rw [← B.count_at,← count,hi]
        exact le_rfl
      rw [← eq]
      exact B.reg.final ⟨i.1,⟨i.2.val,e⟩⟩ count
  simp only [addition,hi,↓reduceIte]

end Forecast
end GMP.Panels.FrozenChart
