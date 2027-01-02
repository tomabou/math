import NR15.Tier.ZaAmount
import NR15.Tier.ZaFirst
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



def pickStep (vs : Fast.Ranges) (v : Fast.Totals) (earliest : Mem ℕ) (o i k : ℕ)
    (a : ℕ × Bool) : ℕ × Bool :=
  if o < cut vs.1 k then a
  else let e := cut vs.1 (k+1)
       (a.1 + Fast.amount v (vs.2.1 k i) (min (o+1) e),
        if o < e then decide (earliest k ≤ o) else a.2)

def pick (vs : Fast.Ranges) (v : Fast.Totals) (earliest : Mem ℕ) (o i : ℕ) :=
  scan (0,false) (pickStep vs v earliest o i)

local notation "P" => pick vs (Fast.totals x) earliest o i.val

theorem before (h : Fast.Good x vs) (d : x.width = n) (e : k ≤ vs.1.1) (b : ks ≤ o) :
    ((P k).1:ℤ) = (R).tall ks i := by
  induction k with
  | zero =>
    rw [h.partition.zero]
    simp [pick,scan,Route.tall]
  | succ k ih =>
    have a := (h.partition.step _ e).le.trans b
    have y := ih (Nat.le_of_succ_le e) a
    rw [total h d e,← y]
    unfold pick
    rw [scan,pickStep,ite_eq_right (not_lt.mpr a)]
    dsimp only
    rw [min_eq_right (show cut dv (k+1) ≤ o+1 by omega)]
    exact Nat.cast_add _ _

theorem stays (h : Fast.Good x vs) (p : k ≤ m) (u : m ≤ vs.1.1) (q : o < ks) :
    pick vs v earliest o l m = pick vs v earliest o l k := by
  induction m,p using Nat.le_induction with
  | base => rfl
  | succ m p ih =>
    have g := Nat.le_of_succ_le u
    have a := q.trans_le (h.partition.mono p g)
    rw [pick,scan,pickStep,ite_eq_left a]
    exact ih g

theorem picked (h : Fast.Good x vs) (d : x.width = n)
    (z : ∀ i : Fin n, marks i.val = true ↔ μ i) (b : o < x.count) (i : Fin n) :
    let t := pick vs (Fast.totals x) (entries n vs marks) o i.val vs.1.1
    (t.1 : ℤ) = (R).tall (o+1) i ∧ (t.2 = true ↔ activeMark (R) μ o) := by
  obtain ⟨k,e,a,g⟩ := h.partition.inside b
  have w := entries_spec (root:=root) (H:=H) h d z e a g
  have r := before (i:=i) (earliest:=entries n vs marks) (root:=root) (H:=H) h d e.le a
  dsimp only
  rw [stays h e le_rfl g,slice h d e (a.trans (Nat.le_succ o)) g,← r]
  unfold pick
  rw [scan,pickStep,ite_eq_right (not_lt.mpr a)]
  dsimp only
  rw [min_eq_left (show o+1 ≤ cut dv (k+1) from g),
    ite_eq_left g]
  exact ⟨Nat.cast_add _ _,decide_eq_true_iff.trans w⟩

end NR15.Ruler
