import NR53.WideLabSubspace

/-! D.6. The same assembled contact form yields the odd restriction at a cut and the corrected contact form on its strict descendants. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "Iso" => (I → F) ≃ₗ[F] (I → F)
variable {p s q t : I → ℤ} {L : Set I} {a b i j k : I}
  {w d l : ℤ} {x y : Ext F (I → F)}
  {B G C H : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {A Z : Form F (I → F)}
  {v : I → F} {P : FamilyOut F I}
variable {f g : Dual F (I → F)} {M N : (I → F) ≃ₗ[F] (I → F)}

variable {z z' : I} {W X Y : List I}
  {P₀ P₁ : (I → F) →ₗ[F] (I → F)}

variable {T : Set I}

def inner (a : I) (M : Iso) (Z : Form F (I → F)) :=
  without a (Z.pull M.toLinearMap)

theorem Compact.restrict (r : Compact L T p s a b M Z G)
    (off : Confined B L) (o : z ∉ L) (o' : z' ∉ L)
    (localA : ∀ i ∈ L, ∀ j ∈ L, A.val (axis F i) (axis F j) = 0)
    (u : i ∈ insert z' L) (v : j ∈ insert z' L) :
    (fullForm a b z z' M Z A B).val (axis F i) (axis F j) =
    (cutForm a z' M Z B).val (axis F i) (axis F j) := by
  let c := mat B (axis F i)
  let d := mat B (axis F j)
  let x := M (slot F a z' c)
  let y := M (slot F a z' d)
  have h : Deferred.supported L x := r.supported (old_slot off r.held.initial o' u)
  have k : Deferred.supported L y := r.supported (old_slot off r.held.initial o' v)
  have t : (inserted b z A).val x y = 0 := by
    change (arc z (coord F b)).val x y + A.val (slot F b z x) (slot F b z y) = 0
    rw [arc_clear z _ (h z o) (k z o),zero_add]
    exact (h.slot r.held.current o).zero (k.slot r.held.current o) localA
  let m := (form B).val (axis F i) (axis F j)
  let n := (arc z' (coord F a)).val c d
  change m + (n + (Z.val x y + (inserted b z A).val x y)) = m + (n + Z.val x y)
  rw [t,add_zero]

theorem include_entry (B : Op) (A : Form F (I → F)) (i j : I) :
    (includeOld B A).val (axis F i) (axis F j) =
    (form B).val (axis F i) (axis F j) + A.val (mat B (axis F i)) (mat B (axis F j)) := rfl

theorem Compact.below (r : Compact L T p s a b M Z G)
    (off : Confined B L) (o : z ∉ L) (o' : z' ∉ L)
    (localA : ∀ i ∈ L, ∀ j ∈ L, A.val (axis F i) (axis F j) = 0)
    (u : i ∈ L) (v : j ∈ L) :
    (fullForm a b z z' M Z A B).val (axis F i) (axis F j) =
    (includeOld B (inner a M Z)).val (axis F i) (axis F j) := by
  rw [r.restrict off o o' localA (.inr u) (.inr v)]
  rw [cutForm,include_entry,include_entry,inner]
  have h₀ : a ≠ z' := fun e => o' (e ▸ r.held.initial)
  rw [erase_pair (old_supported off u z' o') (old_supported off v z' o') h₀]

end NR53.Wedge.Spin.Deferred
