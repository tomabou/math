import NR15.Flag.VirtualFragments
import NR53.TieLabSpliceAddress
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Stretch
open NR53.Postorder.Split NR53.Contacts.Remap
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m i j k l o t d : ℕ}
  {σ : Mem ℕ} {D : Table}
local notation "at₀" => NR53.Postorder.Split.cut


open NR53.Repair.Actual.Forest
variable {f a : Mem ℕ} {μ ν : Replace.Packet F}

def readRow (w : ℕ) (D : Table) (σ f a : Mem ℕ) (k i : ℕ) : ℕ :=
  f (a ((σ (at₀ D k)-1)*w+i))

def indices (w : ℕ) (D : Table) (σ f a : Mem ℕ) : Mem ℕ :=
  Flat.image 0 D.1 w (readRow w D σ f a)

structure Stamped (μ ν : Replace.Packet F) (f : Mem ℕ) : Prop where
  size : ν.2.1.1 = μ.2.1.1
  order : Mapped μ.1 ν.1 f
  rows : ∀ i < μ.1, (ν.2.1.2 (f i)).1 = (μ.2.1.2 i).1 ∧ ν.2.2 (f i) = μ.2.2 i
  sparse : ∀ k < ν.1, (∀ i < μ.1, f i ≠ k) → ∀ h, h ≠ (ν.2.1.2 k).1 → ν.2.2 k h = 0

namespace Stamped
variable (v : Stamped μ ν f) (u : Splice.Sound n (μ,D,a))
include v u
local notation "bands" => color (Prod.fst μ) D f
local notation "chunks" => divide (Prod.fst ν) (bands)

theorem sound : Splice.Sound n (ν,(chunks),indices ν.2.1.1 (chunks) (bands) f a) := by
  have y := v.order.uniform u.blocks (fun k => (ν.2.1.2 k).1) (fun i h => (v.rows i h).1)
  refine ⟨v.size.trans u.width,y,?_⟩
  intro k p o c₁ c₂ i b e g
  change k < (chunks).1 at p
  change i < ν.2.1.1 at b
  change i ≠ (ν.2.1.2 o).1 at e
  change ν.2.2 o i ≠ 0 at g
  change at₀ (chunks) k ≤ o at c₁
  change o < at₀ (chunks) (k+1) at c₂
  change indices ν.2.1.1 (chunks) (bands) f a (k*ν.2.1.1+i) = o
  obtain ⟨j,w,rfl⟩ : ∃ j < μ.1, f j = o := by
    by_contra! h
    exact g (v.sparse o (c₂.trans_le (y.upper p)) h i e)
  rw [(v.rows j w).1] at e
  rw [(v.rows j w).2] at g
  obtain ⟨l,h,w₀,q₁,q₂⟩ := located u.blocks w
  have a₀ : a (l*μ.2.1.1+i) = j :=
    u.tracks l h j q₁ q₂ i (b.trans_eq v.size) e g
  rw [indices,Nat.mul_comm k,Flat.read _ _ p b,readRow,(constant p c₁ c₂).1,
    v.order.read w,w₀,Nat.add_sub_cancel,v.size,a₀]

theorem short : (chunks).1 ≤ D.1 + 2*(ν.1 - μ.1) :=
  v.order.limit u.blocks

end Stamped

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Stretch

