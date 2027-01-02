import NR15.Exception.Crew

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception.Crew

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur NR15.Compact
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M v x y h : ℕ} [NeZero n]
  {i j : Fin n} {A B K : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {Y V X : Grid F}
  {m : Mem Bool} {w : Mem ℕ} {R D : Directory}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {Z : Finset (Fin n)} {g : Fin n → Fin n} {bad : Finset ℕ}
local notation "tip" => Old.pin n κ

local notation "ars" => axisId a w v
local notation "ts" => timesId a κ w v
local notation "src" => point κ
local notation "val₀" => group κ w


theorem old_row (f : Mem Bool) (h : t ≤ u) (c : k < (enumerate f t).1) :
    (enumerate f u).2 k = (enumerate f t).2 k ∧ k < (enumerate f u).1 := by
  induction u, h using Nat.le_induction with
  | base => exact ⟨rfl,c⟩
  | succ u h ih =>
    change (if f u then pushId u (enumerate f u) else enumerate f u).2 k = _ ∧
      k < (if f u then pushId u (enumerate f u) else enumerate f u).1
    split
    · exact ⟨(store_other _ _ ih.2.ne).trans ih.1,Nat.lt_succ_of_lt ih.2⟩
    exact ih

def upto (D : Directory) (t : ℕ) := (enumerate (mask D) t).1

theorem keep (e : ¬ mask D t) : upto D (t+1) = upto D t := by
  rw [upto,enumerate,scan,ite_eq_right e]
  rfl

theorem taken (e : mask D t) : upto D (t+1) = upto D t + 1 := by
  rw [upto,enumerate,scan,ite_eq_left e]
  rfl

theorem sequence (e : mask (ts) t) (y : t < κ.1) :
    row (ts) (upto (ts) t) = t ∧ upto (ts) t < count (ts) := by
  let f := mask (ts)
  have h : upto (ts) t < (enumerate f (t+1)).1 := by
    change upto (ts) t < upto (ts) (t+1)
    rw [taken e]
    exact Nat.lt_succ_self _
  have z := old_row f (show t+1 ≤ κ.1 from y) h
  refine ⟨z.1.trans ?_,z.2⟩
  change (if mask (ts) t then pushId t (enumerate f t) else enumerate f t).2 (upto (ts) t) = t
  rw [ite_eq_left e]
  exact store_same .. 


end NR15.Exception.Crew
