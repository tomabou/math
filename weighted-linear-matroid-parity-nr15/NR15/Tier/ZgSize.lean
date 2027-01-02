import NR15.Tier.ZgBuild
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


open NR15.Filtered NR53.Repair.Actual.Sparse
variable {a : ℕ} {sel : Mem Bool} {f : ℕ → Prop} {u : Route F n (Fin n)} {masks : Masks}

open NR15.Log


def output (x : Refill.File F) (vs : Fast.Ranges) (sel : Mem Bool) (k i : ℕ) :=
  term x vs sel k (blockSize vs.1 k) i

theorem make_size (x : Refill.File F) (vs : Fast.Ranges) (sel : Mem Bool) (r k : ℕ) :
    (make x vs sel r k).1 = ∑ j ∈ range k, ∑ i ∈ range r,
      if output x vs sel j i ≠ 0 then 1 else 0 := by
  induction k with
  | zero => simp [make,scan,Log.empty]
  | succ k ih =>
    change (Log.append _ (output x vs sel k) (make x vs sel r k) r).1 = _
    rw [append_size,ih,sum_range_succ]

theorem event_limit (h : Sparse.Listed n a x vs)
    (w : ∀ o < x.count, sel o = true → looseRow u (R) (checkpoints ws.1) μ δ o)
    (g : ∀ i, ((loose u (R) x.count (checkpoints ws.1) μ δ i).card:ℤ) ≤ 8*δ+10)
    (i : Fin n) :
    ∑ k ∈ range vs.1.1, (if output x vs sel k i.val ≠ 0 then 1 else 0:ℕ) ≤
      (8*δ+10).toNat := by
  have b := slice_count h w i
  have z := g i
  refine le_trans ?_ (b.trans (by omega))
  rw [← Finset.sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  apply card_le_card
  intro k h
  exact mem_filter.mpr (mem_filter.mp h)

theorem compact_size (h : Sparse.Listed n a x vs) (d : r ≤ n)
    (w : ∀ o < x.count, sel o = true → looseRow u (R) (checkpoints ws.1) μ δ o)
    (g : ∀ i, ((loose u (R) x.count (checkpoints ws.1) μ δ i).card:ℤ) ≤ 8*δ+10) :
    (compact x vs sel r).1 ≤ r * (8*δ+10).toNat := by
  rw [compact,make_size,sum_comm]
  exact (sum_le_sum (fun i e => event_limit h w g ⟨i,(mem_range.mp e).trans_le d⟩)).trans
    (by simp)

end NR15.Ruler
