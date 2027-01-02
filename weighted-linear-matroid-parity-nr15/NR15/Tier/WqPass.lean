import NR15.Tier.WqSort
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


theorem same_rank (c : k < x.count)
    (u : LateAt x n k i ↔ LateAt x n k j) :
    rank x n (k+1) i ≤ rank x n (k+1) j ↔ rank x n k i ≤ rank x n k j := by
  refine ⟨fun h => le_of_not_gt (fun b => h.not_gt (order_eq c u.symm b)),?_⟩
  intro h
  rcases lt_or_eq_of_le h with t|t
  · exact (order_eq c u t).le
  rw [order_inj x n k t]

theorem next_rank (c : k < x.count) (i j : Fin n) :
    rank x n (k+1) i ≤ rank x n (k+1) j ↔
      (¬LateAt x n k i ∧ LateAt x n k j) ∨
      ((LateAt x n k i ↔ LateAt x n k j) ∧ rank x n k i ≤ rank x n k j) := by
  by_cases s : LateAt x n k i
  · by_cases t : LateAt x n k j
    · simpa only [s,t,not_true,false_and,false_or,iff_self,true_and] using
        same_rank c (iff_of_true s t)
    simp [s,t,(order_ne c t s).not_ge]
  by_cases t : LateAt x n k j
  · simp [s,t,(order_ne c s t).le]
  simpa [s,t] using same_rank c (iff_of_false s t)

theorem Sync.step (u : Sync x y e Z k l) (c : k < x.count)
    (d : l < y.count) (z : Match x y e k l) :
    Sync x y e Z (k+1) (l+1) := by
  have t (i) (h : i ∈ Z) : LateAt x n k (e i) ↔ LateAt y m l i := by
    simp only [LateAt,← z.area,z.card,u.size i h]
  refine ⟨?_,?_,?_,?_⟩
  · intro i h
    simp only [price_succ,← z.area,z.pin,z.len,u.price i h]
  · intro i h
    rw [Restitch.extent,Restitch.extent]
    simp only [← z.area,z.card,u.size i h]
  · intro i h
    rw [favored,favored]
    simp only [← z.area,z.pin,z.wide,u.fave i h]
  intro i h j g
  rw [next_rank c,next_rank d,t i h,t j g,u.rel _ h _ g]

end NR15.Vote
