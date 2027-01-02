import NR15.Tier.MarketRight
/-! Bounds needed for unpacking the sparse labels. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Root
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}

theorem sparse_size (n : ℕ) (L : Ids) : (Sparse.touched n L).card ≤ L.1 := by
  have b : (Sparse.touched n L).image Fin.val ⊆ (range L.1).image L.2 := by
    intro j t
    obtain ⟨i,m,rfl⟩ := mem_image.mp t
    obtain ⟨k,l,e⟩ := Sparse.mem_touch.mp m
    exact mem_image.mpr ⟨k,mem_range.mpr l,e⟩
  have e := card_le_card b
  rw [card_image_of_injective _ Fin.val_injective] at e
  exact e.trans (card_image_le.trans_eq (card_range _))

namespace Desk
open NR53.Phys.Bands
variable (d : Desk F) (α : Passes F σ) (β : SignedTerminal.Solver α)

theorem rows_small (i : d.J) : Deal.rows (d.box i) ≤ Digit.height d.x := by
  let x := d.localize i
  let s := Bands.rows (Level.row x.X x.n) (fiber (currentPin x.n x.X) x.j)
  have t : s.card = Deal.rows (d.box i) := x.site.total
  have b : s.image Fin.val ⊆ range (Digit.height d.x) := by
    intro j y
    obtain ⟨k,m,rfl⟩ := mem_image.mp y
    exact mem_range.mpr (Level.row_iff.mp (in_rows.mp m).2)
  have e := card_le_card b
  rwa [card_image_of_injective _ Fin.val_injective,t,card_range] at e

theorem pairs_small (i : d.J) : pairs (d.box i) ≤ d.t.pairs := by
  have h := Fintype.card_le_of_injective (d.pick i) (d.pick i).injective
  simpa only [Fintype.card_fin] using h

theorem slip_small (i : d.J) (y : d.Y α β i) :
    (slips (d.data α β i) y.val).1.1 ≤ 2*Digit.height d.x + 2 := by
  rw [d.read_card]
  have b : (d.tags α β i y).card ≤ 2*Deal.rows (d.box i)+2 :=
    (sparse_size _ _).trans ((d.result α β i).sparse y)
  refine le_trans (card_map (d.pick i)).le ?_
  exact b.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (d.rows_small i)) _)

end Desk
end NR15.Tier.Market
