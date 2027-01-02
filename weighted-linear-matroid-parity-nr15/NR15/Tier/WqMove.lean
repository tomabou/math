import NR15.Tier.WqPass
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


theorem Sync.left (u : Sync x y e Z k l) (c : k < x.count)
    (h : ∀ i ∈ Z, ¬Selected x n k (e i)) :
    Sync x y e Z (k+1) l := by
  have v (i) (w : i ∈ Z) : ¬LateAt x n k (e i) := fun a => h _ w a.1
  refine ⟨?_,?_,?_,?_⟩
  · intro i t
    rw [price_succ,ite_eq_right (h i t),u.price _ t]
  · intro i t
    rw [Restitch.extent,ite_eq_right (h i t),u.size _ t]
  · intro i t
    rw [favored,ite_eq_right (h i t)]
    exact u.fave _ t
  intro i t j g
  rw [same_rank c (iff_of_false (v i t) (v j g))]
  exact u.rel _ t _ g

theorem Sync.right (u : Sync x y e Z k l) (c : l < y.count)
    (h : ∀ i ∈ Z, ¬Selected y m l i) :
    Sync x y e Z k (l+1) := by
  have v (i) (w : i ∈ Z) : ¬LateAt y m l i := fun a => h _ w a.1
  refine ⟨?_,?_,?_,?_⟩
  · intro i t
    rw [price_succ,ite_eq_right (h i t),u.price _ t]
  · intro i t
    rw [Restitch.extent,ite_eq_right (h i t),u.size _ t]
  · intro i t
    rw [favored,ite_eq_right (h i t)]
    exact u.fave _ t
  intro i t j g
  rw [same_rank c (iff_of_false (v i t) (v j g))]
  exact u.rel _ t _ g

theorem Sync.shift (u : Sync x y e Z b 0) (c : b+l ≤ x.count) (d : l ≤ y.count)
    (h : ∀ t < l, Match x y e (b+t) t) :
    Sync x y e Z (b+l) l := by
  induction l with
  | zero => exact u
  | succ l ih =>
    rw [Nat.add_succ] at c ⊢
    exact (ih (Nat.le_of_succ_le c) (Nat.le_of_succ_le d)
      (fun t h₀ => h _ (Nat.lt_succ_of_lt h₀))).step c d (h l (Nat.lt_succ_self _))

theorem Sync.initial (s : StrictMono e) (a : ∀ i ∈ Z, x.table.2 (e i).val = y.table.2 i.val)
    (b : k ≤ x.count) (w : ∀ o < k, ∀ i ∈ Z, ¬Selected x n o (e i)) :
    Sync x y e Z k 0 := by
  induction k with
  | zero => exact Sync.start s a
  | succ k ih =>
    exact (ih (Nat.le_of_succ_le b) (fun o t => w o (Nat.lt_succ_of_lt t))).left b
      (w k (Nat.lt_succ_self _))

end NR15.Vote
