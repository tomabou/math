import FastLDMI.Window.Conform.Cache

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional
noncomputable section
namespace Conform
variable {V U K : Type} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U] [Field K]
  {i j h k : V} {a b : U} {l t : ℤ} {p q r : V → ℤ} {f g : V → K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {C D : V → Prop} {m d : V → V} {e : U → V} {x y : Store V K}

theorem same_labels (w : ∀ i j, m i = m j ↔ d i = d j) (X : Matrix V V K) :
    remainder m X = remainder d X := by
  ext i j
  simp only [remainder,Matrix.sub_apply,Tier.Sectional.diagonal,of_apply,w]

theorem merge_mask (w : Merges d m) (X : Matrix V V K) :
    remainder m (remainder d X) = remainder m X := by
  ext i j
  by_cases t : m i = m j
  · rw [remainder_between _ _ _ _ t,remainder_between _ _ _ _ t]
  simp [remainder,Matrix.sub_apply,diagonal_out t,
    diagonal_out (show d i ≠ d j from fun s => t (w s))]

theorem between_mask (v : ∀ i j, m i = m j → X i j = 0) : remainder m X = X := by
  ext i j
  rw [remainder,Matrix.sub_apply]
  by_cases t : m i = m j
  · rw [diagonal_in t,v _ _ t,sub_zero]
  rw [diagonal_out t,sub_zero]

theorem mask_add (v : Aligned m Z) (X : Matrix V V K) : remainder m (X+Z) = remainder m X := by
  ext i j
  by_cases t : m i = m j
  · rw [remainder_between _ _ _ _ t,remainder_between _ _ _ _ t]
  rw [remainder,remainder,Matrix.sub_apply,Matrix.sub_apply,diagonal_out t,diagonal_out t,
    add_apply,show Z i j = 0 from of_not_not fun n => t (v n),add_zero]

theorem mask_change (v : Aligned m A) (X : Matrix V V K) :
    remainder m (Table.inBasis A X) = Table.inBasis A (remainder m X) := by
  rw [remainder,diagonal_change v,remainder]
  simp only [Table.inBasis,mul_sub,sub_mul]

theorem mask_sheet (w : Merges d m) (v : Aligned m A) (X : Matrix V V K) :
    remainder m (Table.inBasis A (remainder d X)) = remainder m (Table.inBasis A X) := by
  rw [mask_change v,merge_mask w,mask_change v]


end Conform

end
end FastLDMI.Gliding
