import NR15.Tier.ZiFact
import NR15.Tier.ZjForm
import NR15.Tier.ZjAct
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


variable {A G : Matrix (Fin n) (Fin n) F} {z : Log.Book F}

def trim (n r : ℕ) (x : Mem F) :=
  fun i : Fin n => if i.val < r then x i.val else 0

theorem trim_eq (n r : ℕ) (x : Mem F) :
    trim n r x = restrictor n r F *ᵥ data n x := by
  ext i
  simp [trim,restrictor,data,Matrix.mulVec_diagonal]

theorem Usable.act (h : Usable n r δ A z) (x : Grid F) (mode : Bool) (d : k < m) :
    Log.Acts mode A (trim n r (x k)) (trim n r (Log.act m mode z x k)) := by
  rw [trim_eq,trim_eq]
  exact h.maps.apply (h.valid.act x mode d)

structure Prepared (u v : Route F n (Fin n)) (k l r : ℕ) (vs : Fast.Ranges)
    (μ : Fin n → Prop) (δ : ℤ) (z : Record F) : Prop where
  left : Correct u u vs μ δ k z.1.1
  right : Correct u v vs μ δ l z.1.2
  before : Usable n r δ (looseMatrix u u k (checkpoints vs.1) μ δ) z.2.1
  after : Usable n r δ (looseMatrix u v l (checkpoints vs.1) μ δ) z.2.2

theorem prepared (h : Sparse.Listed n a x vs) (d : Sparse.Listed n a y ws)
    (z : ∀ i : Fin n, marks i.val = true ↔ μ i)
    (b : Boundaries (R) (S) color x.count y.count G (checkpoints dv) μ δ)
    (p : r ≤ n) (w : r = n ∨ r = a) :
    Prepared (R) (S) x.count y.count r vs μ δ (render x y vs ws marks δ r) := by
  obtain ⟨f,g⟩ := both h d z b
  exact ⟨f,g,f.ready h p w b.oldThin,g.ready d p w b.newThin⟩

end NR15.Ruler
