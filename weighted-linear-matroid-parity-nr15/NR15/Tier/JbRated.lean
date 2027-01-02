import NR15.Tier.WqOrder
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Vote
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Front Phys Branched Branched.Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m b l t : ℕ}
  {x y : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}
open Wedge.Spin
open scoped Classical
variable {α : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L X : Set (Fin n)} {σ : Session F (Fin n)} {D : Postorder.Job F}
  {g : Fin n ≃ Fin D.width} {κ : Archive F (Fin n)} {k : ℕ}
variable {e : Fin m ↪ Fin n} {a h : Fin m}
open Branched.Restitch
set_option maxHeartbeats 1000000

variable [NeZero n]


theorem repeatable (v : Played (orderTag n x.tape) L π)
    (u : ∀ i, π i = x.table.2 i.val)
    (z : Kept (orderTag n x.tape).Known true 0 α π q s P₀ B)
    (w : x.count = α.nodes) : Rated x n := by
  let e := Function.Embedding.refl (Fin n)
  have t : Crop.Slots e (orderTag n x.tape) (Refill.tag x n) :=
    ⟨rfl,fun _ _ _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ h => h,
      fun _ _ _ => rfl⟩
  have d : L ⊆ Set.range e := fun i _ => ⟨i,rfl⟩
  refine ⟨v.ordering t d (fun i _ => (u i).symm),better v t d (fun i _ => (u i).symm),?_⟩
  intro k h
  obtain ⟨i,_,a,_⟩ := z.taped.colors (Nat.zero_le k) (by rw [zero_add,← w];exact h)
  change (x.tape.2.1.2 k).1 = i.val at a
  change (x.tape.2.1.2 k).1 = _
  simp [pin,a,i.isLt]

end NR15.Vote
