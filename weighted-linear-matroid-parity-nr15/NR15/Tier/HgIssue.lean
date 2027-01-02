import NR15.Tier.ZjPack
import NR15.Tier.HfPair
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


def issue (x y : Refill.File F) (vs ws : Fast.Ranges) (marks : Mem Bool) (δ : ℤ) :
    Log.Ledger F :=
  let joint := (render x y vs ws marks δ x.width).2
  let rows := (render x y vs ws marks δ x.rows).2
  ((joint.1,rows.1),(joint.2,rows.2))

structure Short (n a k : ℕ) (z : Log.Ledger F) : Prop where
  old : z.1.1.1 ≤ n*k
  oldRows : z.1.2.1 ≤ a*k
  new : z.2.1.1 ≤ n*k
  newRows : z.2.2.1 ≤ a*k

theorem issued {G : Matrix (Fin n) (Fin n) F}
    (h : Sparse.Listed n x.rows x vs) (d : Sparse.Listed n x.rows y ws) (w : x.rows ≤ n)
    (z : ∀ i : Fin n, marks i.val = true ↔ μ i)
    (b : Boundaries (R) (S) color x.count y.count G (checkpoints dv) μ δ) :
    let c := issue x y vs ws marks δ
    Traces x.rows (looseMatrix (R) (R) x.count (checkpoints dv) μ δ) c.1 ∧
    Traces x.rows (looseMatrix (R) (S) y.count (checkpoints dv) μ δ) c.2 ∧
    Short n x.rows (8*δ+10).toNat c := by
  have p := prepared h d z b le_rfl (.inl rfl)
  have q := prepared h d z b w (.inr rfl)
  unfold issue
  rw [h.width]
  exact ⟨⟨p.before.valid,p.before.maps.total.symm,q.before.valid,q.before.maps⟩,
    ⟨p.after.valid,p.after.maps.total.symm,q.after.valid,q.after.maps⟩,
    p.before.count,q.before.count,p.after.count,q.after.count⟩

end NR15.Ruler
