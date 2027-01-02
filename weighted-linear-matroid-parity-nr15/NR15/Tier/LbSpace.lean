import NR15.Tier.HgIssue
import NR15.Tier.LaJoin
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
local notation "R" => Old.route root x H
local notation "S" => Old.route root y H'
local notation "dv" => Prod.fst vs
local notation "ks" => cut dv k
local notation "ke" => cut dv (k+1)


open NR15.Filtered NR53.Repair.Actual.Sparse
variable {a : ℕ} {sel : Mem Bool} {f : ℕ → Prop} {u : Route F n (Fin n)} {masks : Masks}

open NR15.Log


theorem collect_price (vs : Fast.Ranges) (m : Masks) (h : r ≤ x.width) :
    ((collect x vs m r).1:ℝ) ≤ charge x vs := by
  have d : (collect x vs m r).1 ≤ vs.1.1*r := by
    rw [collect,compact,make_size]
    apply le_trans (b := ∑ _j ∈ range vs.1.1, ∑ _i ∈ range r, (1:ℕ))
    · exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split <;> simp
    simp
  unfold charge
  apply le_trans (Nat.cast_le.mpr d)
  rw [Nat.cast_mul,mul_comm]
  exact mul_le_mul (by have : (r:ℝ) ≤ x.width := by exact_mod_cast h
                       linarith [Nat.cast_nonneg (α := ℝ) x.count])
    (by linarith) (by positivity) (by positivity)

theorem fit_issue {t : ℝ} (rx : charge x vs ≤ t) (ry : charge y ws ≤ t)
    (h : x.rows ≤ x.width) (e : x.width = y.width) :
    FitsBudget (issue x y vs ws marks δ) t := by
  let c := classifyBoth x y vs ws marks δ
  exact ⟨⟨(collect_price vs c.1 le_rfl).trans rx,(collect_price vs c.1 h).trans rx⟩,
    ⟨(collect_price ws c.2 e.le).trans ry,(collect_price ws c.2 (h.trans e.le)).trans ry⟩⟩

theorem charge_extent {t : ℝ} (h : Sparse.Extent n a (x,vs))
    (p : (n:ℝ) ≤ t) (q : (a:ℝ) ≤ t) (s : (a:ℝ)*n ≤ t) (o : 1 ≤ t) :
    charge x vs ≤ 100*t := by
  have hw : x.width = n := h.width
  have hc : (x.count:ℝ) ≤ 10*n := by exact_mod_cast (show x.count ≤ 10*n from h.count)
  have hb : (vs.1.1:ℝ) ≤ 4*a+2 := by exact_mod_cast (show vs.1.1 ≤ 4*a+2 from h.blocks)
  unfold charge
  rw [hw]
  refine le_trans (mul_le_mul (show (n:ℝ)+x.count+1 ≤ n+10*n+1 by linarith)
    (show (vs.1.1:ℝ)+1 ≤ 4*a+3 by linarith) (by positivity) (by positivity)) ?_
  linarith

end NR15.Ruler
