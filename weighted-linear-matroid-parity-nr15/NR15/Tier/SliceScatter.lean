import NR15.Tier.SliceForm
import NR15.Tier.MarketPlant
/-! Restore the global axis addresses of a short dense reply.
A write is made for each entry of this one rectangle. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Wire.Partial
open NR53 NR53.Phys NR53.Skew NR53.Wedge Classical Matrix Finset
open GridOp NR15.Tier.Market
variable {F : Type} [Field F] [DecidableEq F]
variable {r h n a b m : ℕ} {M : Rects F}
  {d : Fin b ↪ Fin h} {f : Fin m ↪ Fin n}
  {D U : Mem ℕ}



def row (m : ℕ) (U : Mem ℕ) (v : Mem F) : Mem F :=
  plant 0 m (fun _ => true) U v
def spread (b m : ℕ) (D U : Mem ℕ) (L : Grid F) : Grid F :=
  plant (fun _ => 0) b (fun _ => true) D (tab (fun _ => 0) b (fun i => row m U (L i)))

theorem place {Y : Type} {v : Mem Y} (c : Y) (p : lists d D)
    (i : Fin b) :
    plant c b (fun _ => true) D v (d i).val = v i.val := by
  refine plant_at _ _ _ _ _ _ _ ⟨i.val,i.isLt,rfl,p i⟩ ?_
  intro k t _ l
  have y : (⟨k,t⟩ : Fin b) = i := d.injective (Fin.ext ((p ⟨k,t⟩).symm.trans l))
  exact congrArg v (congrArg Fin.val y)

theorem restored (c : lists d D) (p : lists f U) (L : Grid F) (i : Fin b) (j : Fin m) :
    spread b m D U L (d i).val (f j).val = L i.val j.val := by
  rw [spread,place _ c i,tab_in _ _ i.isLt]
  exact place _ p j

theorem restored_at (c : lists f U) (L : Grid F) (i j : Fin m) (t : i.val < a) (v : a ≤ m) :
    spread a m U U L (f i).val (f j).val = L i.val j.val := by
  let g := (Fin.castLEEmb v).trans f
  have r : lists g U := fun k => c (Fin.castLE v k)
  exact restored r c L (⟨i.val,t⟩ : Fin a) j

end NR15.Tier.Wire.Partial
