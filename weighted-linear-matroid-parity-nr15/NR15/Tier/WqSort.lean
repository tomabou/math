import NR15.Tier.WqState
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


def synthetic (x : Refill.File F) (n : ℕ) : Postorder.Job F :=
  (boundPacket n x.tape,fun _ => 0, fun _ => false, fun _ _ => 0)

theorem tables (x : Refill.File F) (n : ℕ) :
    Restitch.Chart x (synthetic x n) (Equiv.refl (Fin n)) (Function.Embedding.refl _) := by
  refine ⟨rfl,fun _ _ j _ => ⟨j,rfl⟩,?_⟩
  intro k h i
  change tab (fun _ => false) x.count (fun k => (x.flags k).2.2.2.2) k i.val = true ↔ _
  rw [tab_in _ _ h]
  rfl

theorem order_inj (x : Refill.File F) (n k : ℕ) : Function.Injective (rank x n k) :=
  (Heavy.order n (masksOf x.tape) k).inj

theorem order_eq (c : k < x.count) (u : LateAt x n k i ↔ LateAt x n k j)
    (t : rank x n k i < rank x n k j) : rank x n (k+1) i < rank x n (k+1) j := by
  let D := synthetic x n
  have b := tables x n
  exact Heavy.prior (Heavy.order n D.rankInput.2 k) (q:=D.rankInput.2 k)
    i.isLt j.isLt (Bool.eq_iff_iff.mpr ((b.late c i).trans (u.trans (b.late c j).symm))) t

theorem order_ne (c : k < x.count) (s : ¬LateAt x n k i) (t : LateAt x n k j) :
    rank x n (k+1) i < rank x n (k+1) j := by
  let D := synthetic x n
  have b := tables x n
  exact Heavy.behind (Heavy.order n D.rankInput.2 k) (q:=D.rankInput.2 k)
    i.isLt j.isLt (Bool.eq_false_iff.mpr (mt (b.late c i).mp s)) ((b.late c j).mpr t)

end NR15.Vote
