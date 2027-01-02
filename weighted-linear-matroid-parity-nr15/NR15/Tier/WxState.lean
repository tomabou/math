import NR15.Tier.WwPair
import NR15.Tier.WqMove
import NR15.Tier.WvProject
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

variable {Z : Set (Fin m)}

variable [NeZero n] [NeZero m]

variable {R : ℕ → ℕ → Prop}
local notation "L₀" => Old.area n (Refill.File.tape x)
local notation "L₁" => Old.area m (Refill.File.tape y)
local notation "s₀" => Old.pin n (Refill.File.tape x)
local notation "s₁" => Old.pin m (Refill.File.tape y)
local notation "m₀" => Old.basis n (Refill.File.tape x)
local notation "m₁" => Old.basis m (Refill.File.tape y)
local notation "f₀" => Old.delta n (Refill.File.tape x)
local notation "f₁" => Old.delta m (Refill.File.tape y)

structure RowFacts (x : Refill.File F) (n : ℕ) [NeZero n] (k : ℕ) : Prop where
  name : (x.flags k).1 = (Old.pin n x.tape k).val
  active : Old.pin n x.tape k ∈ Old.area n x.tape k
  support : ∀ i, Old.delta n x.tape k i ≠ 0 → i ∈ Old.area n x.tape k

structure States (x y : Refill.File F) (e : Fin m ↪ Fin n)
    (Z : Set (Fin m)) (k l : ℕ) [NeZero n] [NeZero m] : Prop
    extends Sync x y e Z k l where
  rows : ∀ z i, i ∈ Z → Old.basis n x.tape k z (e i) = Old.basis m y.tape l (z ∘ e) i

theorem States.zero (s : StrictMonoOn e Z)
    (a : ∀ i ∈ Z, x.table.2 (e i).val = y.table.2 i.val) : States x y e Z 0 0 := by
  refine ⟨⟨a,fun _ _ => rfl,fun _ _ => Iff.rfl,?_⟩,fun _ _ _ => rfl⟩
  intro i u j v
  rw [rank_zero,rank_zero,rank_zero,rank_zero]
  exact s.le_iff_le u v

theorem file_next (z : Fin n → F) (i : Fin n) (x : Refill.File F) (k : ℕ) :
    Old.basis n x.tape (k+1) z i = Old.basis n x.tape k z i +
      if i = Old.pin n x.tape k then Old.delta n x.tape k ⬝ᵥ Old.basis n x.tape k z else 0 := by
  let q := Old.basis n x.tape k z
  let d := Old.delta n x.tape k
  let h := Old.pin n x.tape k
  change (Matrix.toLin' (changeAt h d)ᵀ q) i =
    q i + if i = h then d ⬝ᵥ q else 0
  rw [Matrix.toLin'_apply,changeAt,Matrix.transpose_add,
    Matrix.transpose_one,Matrix.add_mulVec,Matrix.one_mulVec,Pi.add_apply]
  congr 1
  change _ ⬝ᵥ _ = _
  by_cases t : i = h
  · rw [ite_eq_left t]
    apply congrArg (fun x => x ⬝ᵥ q)
    ext j
    simp [Matrix.transpose_apply,Matrix.vecMulVec_apply,t]
  rw [ite_eq_right t]
  exact Finset.sum_eq_zero fun j _ => by simp [Matrix.transpose_apply,Matrix.vecMulVec_apply,t]

theorem States.left (u : States x y e Z k l) (c : k < x.count) (b : RowFacts x n k)
    (h : ∀ i ∈ Z, e i ∉ L₀ k) : States x y e Z (k+1) l := by
  refine ⟨u.toSync.left c h,?_⟩
  intro z i r
  have y : e i ≠ s₀ k := fun d => h _ r (d.symm ▸ b.active)
  rw [file_next,ite_eq_right y,add_zero]
  exact u.rows _ _ r

theorem States.right (u : States x y e Z k l) (c : l < y.count) (b : RowFacts y m l)
    (h : ∀ i ∈ Z, i ∉ L₁ l) : States x y e Z k (l+1) := by
  refine ⟨u.toSync.right c h,?_⟩
  intro z i r
  have y : i ≠ s₁ l := fun d => h _ r (d.symm ▸ b.active)
  rw [file_next,ite_eq_right y,add_zero]
  exact u.rows _ _ r

end NR15.Vote
