import NR15.Tier.ZaFirst
import NR15.Tier.ZaAmount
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



/-- Total unmarked block height. Once a marked axis joins an axis, every
later block touching that axis is itself marked. -/
def budget (vs : Fast.Ranges) (v : Fast.Totals) (earliest : Mem ℕ) (i : ℕ) :=
  scan (0:ℕ) (fun k b =>
    if earliest k < cut vs.1 (k+1) then b
    else b + Fast.amount v (vs.2.1 k i) (cut vs.1 (k+1)))

local notation "C" => budget vs (Fast.totals x) (entries n vs marks)

theorem free_tip (h : Fast.Good x vs) (d : x.width = n)
    (z : ∀ i : Fin n, marks i.val = true ↔ μ i)
    (q : RunsTo (R) color x.count) (p : k < vs.1.1)
    (a : 0 < Fast.amount (Fast.totals x) (vs.2.1 k i.val) ke) :
    FreeOf (R) μ ke i ↔ ¬ entries n vs marks k < ke := by
  have e := entered (root:=root) (H:=H) h d p a
  have u := h.partition.next p
  have y : Runs.tip vs.1 k < ke := u.le
  have m := entries_spec (root:=root) (H:=H) h d z p (h.partition.lower p) y
  have r := q _ (h.partition.room p)
  constructor
  · intro b c
    obtain ⟨j,t,w⟩ := m.mp (by omega)
    apply b _ _ w
    rw [← u]
    exact (r.join _ _).mpr (.inr ⟨e,t⟩)
  intro b j c f
  rw [← u] at c
  have g : j ∈ (R).zone (Runs.tip vs.1 k) := by
    rcases (r.join _ _).mp c with a₀|a₀
    · exact r.closed _ _ a₀ e
    exact a₀.2
  exact b (lt_of_le_of_lt (m.mpr ⟨_,g,f⟩) y)

theorem growing (i : ℕ) : Monotone (C i) := by
  refine monotone_nat_of_le_succ ?_
  intro k
  rw [budget,scan]
  split <;> omega

theorem fits (h : Fast.Good x vs) (d : x.width = n) (p : k ≤ vs.1.1) (i : Fin n) :
    (C i.val k:ℤ) ≤ (R).tall ks i := by
  induction k with
  | zero =>
    rw [h.partition.zero]
    exact duration_nonneg _ _ _
  | succ k ih =>
    have b := ih (Nat.le_of_succ_le p)
    rw [total h d p, budget,scan]
    unfold budget at b
    split <;> omega

end NR15.Ruler
