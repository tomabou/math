import NR15.Tier.ZeCount
import NR15.Tier.ZfAppend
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

def make (x : Refill.File F) (vs : Fast.Ranges) (sel : Mem Bool) (r : ℕ) :=
  scan (Log.empty F) fun k z =>
    Log.append (Fast.peak x (Runs.tip vs.1 k)) (term x vs sel k (blockSize vs.1 k)) z r

def compact (x : Refill.File F) (vs : Fast.Ranges) (sel : Mem Bool) (r : ℕ) :=
  make x vs sel r vs.1.1

theorem part_full (e : ∀ i : Fin n, sliceCol n x vs sel k i ≠ 0 → i.val < r) :
    partCol (n:=n) (term x vs sel k (blockSize dv k)) r = sliceCol n x vs sel k := by
  funext i
  change (if i.val < r then sliceCol n x vs sel k i else 0) = _
  by_cases t : sliceCol n x vs sel k i = 0
  · rw [t];simp
  exact if_pos (e i t)

theorem make_correct (h : Sparse.Listed n a x vs) (p : k ≤ vs.1.1) (d : r ≤ n)
    (w : ∀ k < vs.1.1, ∀ i : Fin n, sliceCol n x vs sel k i ≠ 0 → i.val < r)
    (g : ∀ o < x.count, sel o = true ↔ f o) :
    Valid n (make x vs sel r k) ∧
    product n (make x vs sel r k) = chain (shearAt (R)) f ks := by
  induction k with
  | zero =>
    rw [h.good.partition.zero]
    exact ⟨⟨fun _ e => (Nat.not_lt_zero _ e).elim⟩,rfl⟩
  | succ k ih =>
    obtain ⟨t,y⟩ := ih (Nat.le_of_succ_le p)
    have tip : Fast.peak x (Runs.tip dv k) = (pivotAt n x vs k).val :=
      h.pivot _ (h.good.partition.room p)
    let l := make x vs sel r k
    let b := term x vs sel k (blockSize dv k)
    have z : b (pivotAt n x vs k).val = 0 := slice_clear h p
    have v := append_product (s:=pivotAt n x vs k) (z:=l) t z d
    change Valid n (Log.append (Fast.peak x (Runs.tip dv k)) b l r) ∧
      product n (Log.append (Fast.peak x (Runs.tip dv k)) b l r) =
        chain (shearAt (R)) f (cut dv (k+1))
    rw [tip,block_eq h p g]
    refine ⟨v.1,?_⟩
    have a₀ : partCol (n:=n) b r = sliceCol n x vs sel k := part_full (w k p)
    rw [v.2,a₀,show product n l = _ from y]

theorem written (h : Sparse.Listed n a x vs) (d : r ≤ n)
    (w : ∀ k < vs.1.1, ∀ i : Fin n, sliceCol n x vs sel k i ≠ 0 → i.val < r)
    (g : ∀ o < x.count, sel o = true ↔ f o) :
    Valid n (compact x vs sel r) ∧
    product n (compact x vs sel r) = chain (shearAt (R)) f x.count := by
  have y := make_correct (root:=root) (H:=H) h le_rfl d w g
  rw [h.good.partition.last] at y
  exact y

end NR15.Ruler
