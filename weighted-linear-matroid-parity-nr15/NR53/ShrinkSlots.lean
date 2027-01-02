import NR53.ShrinkData

/-! Every scalar field in the restricted packet is obtained from the corresponding original slot, without changing postorder offsets. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Matrix Finset Skew Wedge
variable {F : Type} [Field F] [DecidableEq F] {n m r p h d o : ℕ}
variable {x : Shrink F} {e : Fin m ↪ Fin n} {a : Addresses}
  {s : Fin n → Bool} {i j k : Fin m} {C : Matrix (Fin n) (Fin n) F}
  {π q : Fin n → ℤ} {m₀ : Bool} {α : Spin.Structure (Fin n)}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}

namespace Assign
variable (z : Assign x.1 e s)
include z

theorem slots : Spin.Crop.Slots e (orderTag n x.2.2) (orderTag m x.archive) := by
  have l (i : Fin m) : i.val < x.width := i.isLt.trans_eq z.size.symm
  have q (o : ℕ) (h : o < x.count) :
      (orderTag m x.archive).flags o = x.note o := tab_in _ _ h
  have a (i : Fin m) : x.label i.val = (e i).val := z.label _
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · intro o h i
    unfold Spin.Archive.zone
    rw [q o h]
    change tab false x.width (fun i => (x.entries o).2.2.2.2 (x.label i)) i.val = true ↔ _
    rw [tab_in _ _ (l i),a]
    rfl
  · intro o h
    rw [q o h]; rfl
  · intro o h
    rw [q o h]; rfl
  · intro o h j d
    rw [q o h]
    change x.pos (x.entries o).1 = j.val
    change (x.entries o).1 = (e j).val at d
    rw [d]
    exact z.pos _
  intro o h i
  change rectangle x.count m (rectangle x.count x.width
    (fun o i => x.2.2.2.2 o (x.label i))) o i.val = rectangle x.count n x.2.2.2.2 o (e i).val
  change o < x.count at h
  rw [rectangle_in _ h i.isLt,rectangle_in _ h (l i),rectangle_in _ h (e i).isLt,a]

end Assign

end NR53.Branched
