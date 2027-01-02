import NR15.Tier.XvCount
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



/-- For each block, the earliest row containing a marked axis. -/
def earliestAt (vs : Fast.Ranges) (marks : Mem Bool) (k : ℕ) :=
  scan (cut vs.1 (k+1)) (fun i a => if marks i then min a (vs.2.1 k i) else a)

def entries (n : ℕ) (vs : Fast.Ranges) (marks : Mem Bool) :=
  tab 0 vs.1.1 (fun k => earliestAt vs marks k n)

theorem earliest_iff (vs : Fast.Ranges) (marks : Mem Bool)
    (k o n : ℕ) (e : o < cut vs.1 (k+1)) :
    earliestAt vs marks k n ≤ o ↔ ∃ i < n, marks i = true ∧ vs.2.1 k i ≤ o := by
  induction n with
  | zero => simp [earliestAt,scan,e.not_ge]
  | succ n ih =>
    change (if marks n then min (earliestAt vs marks k n) (vs.2.1 k n)
      else earliestAt vs marks k n) ≤ _ ↔ _
    rw [Nat.exists_lt_succ_right]
    cases z : marks n <;> simp only [Bool.false_eq_true,ite_false,ite_true,min_le_iff,ih,
      false_and,true_and,or_false]

theorem entries_spec (h : Fast.Good x vs) (d : x.width = n)
    (z : ∀ i : Fin n, marks i.val = true ↔ μ i)
    (p : k < vs.1.1) (u : ks ≤ o) (e : o < cut vs.1 (k+1)) :
    entries n vs marks k ≤ o ↔ activeMark (R) μ o := by
  rw [entries,tab_in _ _ p,earliest_iff _ _ _ _ _ e]
  constructor
  · rintro ⟨i,f,y,v⟩
    exact ⟨⟨i,f⟩,(h.live k p o u e i (d.symm ▸ f)).mpr v,(z ⟨i,f⟩).mp y⟩
  rintro ⟨i,a,b⟩
  exact ⟨i.val,i.isLt,(z _).mpr b,(h.live k p o u e _ (d.symm ▸ i.isLt)).mp a⟩

theorem entries_range (vs : Fast.Ranges) (marks : Mem Bool) (p : k < vs.1.1) :
    entries n vs marks k ≤ cut vs.1 (k+1) := by
  rw [entries,tab_in _ _ p]
  clear p
  suffices ∀ m, earliestAt vs marks k m ≤ cut vs.1 (k+1) from this n
  intro m
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    change (if marks m then min (earliestAt vs marks k m) (vs.2.1 k m)
      else earliestAt vs marks k m) ≤ _
    split
    · exact (min_le_left _ _).trans ih
    exact ih

end NR15.Ruler
