import NR15.Tier.ZbCap
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ruler
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Front Phys Branched Branched.Refill
open Postorder.Split Contacts.Remap
open NR15.Radius
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k o t m b l r : ℕ}
  {x y : Refill.File F} {vs ws : Fast.Ranges} {marks : Mem Bool} {μ : Fin n → Prop}
  {i j : Fin n} {δ : ℤ} {v : Fast.Totals} {earliest : Mem ℕ}
  {root : Fin n → Fin n} {H H' : Form F (Fin n → F)} {color : Fin n → Bool}
  {ι : Type*} {T : ι → ℝ}
variable [NeZero n]
local notation "R" => Old.route root x H
local notation "S" => Old.route root y H'
local notation "dv" => Prod.fst vs
local notation "ks" => cut dv k
local notation "ke" => cut dv (k+1)



local notation "C" => budget vs (Fast.totals x) (entries n vs marks)

theorem budget_step (i : ℕ) :
    C i (k+1) =
      if entries n vs marks k < ke then C i k
      else C i k + Fast.amount (Fast.totals x) (vs.2.1 k i) ke := rfl

theorem enough (h : Fast.Good x vs) (d : x.width = n)
    (z : ∀ i : Fin n, marks i.val = true ↔ μ i)
    (q : RunsTo (R) color x.count) (p : k ≤ vs.1.1)
    (a : FreeOf (R) μ ks i) :
    (C i.val k:ℤ) = (R).tall ks i := by
  induction k with
  | zero =>
    rw [h.partition.zero]
    simp [budget,scan,Route.tall]
  | succ k ih =>
    have f : FreeOf (R) μ (cut dv k) i :=
      fun j v => a _ (join_after q (h.partition.step k p).le (h.partition.upper p) v)
    have b := ih (Nat.le_of_succ_le p) f
    rw [total h d p,budget_step]
    split
    next t =>
      have u : Fast.amount (Fast.totals x) (vs.2.1 k i.val) (cut dv (k+1)) = 0 := by
        by_contra! g
        exact (free_tip h d z q p (Nat.pos_of_ne_zero g)).mp a t
      rw [u,b]
      omega
    rw [Nat.cast_add,b]

theorem attained (h : Fast.Good x vs) (d : x.width = n)
    (z : ∀ i : Fin n, marks i.val = true ↔ μ i)
    (q : RunsTo (R) color x.count) (p : k ≤ vs.1.1)
    (a : 0 < C i.val k) :
    ∃ o ∈ checkpoints dv, FreeOf (R) μ o i ∧ (C i.val k:ℤ) ≤ (R).tall o i := by
  induction k with
  | zero => exact (Nat.lt_irrefl _ a).elim
  | succ k ih =>
    by_cases b : C i.val (k+1) = C i.val k
    · rw [b] at a ⊢
      exact ih (Nat.le_of_succ_le p) a
    rw [budget_step] at b
    split at b
    · exact (b rfl).elim
    next f =>
      have v : 0 < Fast.amount (Fast.totals x) (vs.2.1 k i.val) (cut dv (k+1)) := by
        omega
      have j := (free_tip (i:=i) h d z q p v).mpr f
      exact ⟨_,⟨_,p,rfl⟩,j,fits h d p i⟩

end NR15.Ruler
