import NR15.Tier.UmMount
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l r d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

open Phys.Bands

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}

structure Clipped (n : ℕ) [NeZero n] (z : Cabinet F) (μ : Mem Bool) (X : Set (Fin n)) : Prop where
  tape : Charted n (bundle z μ) (shade n z) (dark z μ)
  full : ∀ i : Fin n, i ∈ X → (dark z μ).2 i.val = z.2 i.val
  void : ∀ i : Fin n, i ∉ X → depthOf (dark z μ) i = 0
  fixed : ∀ i j, currentPin n z i = currentPin n z j → i ∈ X → j ∈ X
  same : ∀ o < (bundle z μ).1, ∀ i ∈ Old.area n (bundle z μ) o, ∀ j ∈ Old.area n (bundle z μ) o,
    currentPin n z i = currentPin n z j

theorem Extracted.clipped (a : Extracted z μ X root J M α P A₀) (q : (Repair.printed z).1.1 = n)
    (e : Proper n z) (v : Region X root f (currentPin n z))
    (t : Roots root (currentPin n z) (shade n z) (evalAt n z.1.1.1.2) (piles n z) K M)
    (u : Marked X μ) (s : Sums (piles n z)) : Clipped n z μ X := by
  have h (i : Fin n) : (dark z μ).2 i.val = if i ∈ X then z.2 i.val else blankPile F := by
    have b : i.val < (Roll.layer z).1.1.1 := i.isLt.trans_eq q.symm
    dsimp only [dark,mask]
    simp only [tab_in _ _ b,u i]
    rfl
  refine ⟨⟨(Needles.straight (raw_kept a.kept id) (raw_ripe α)
    (a.count.trans (raw_nodes _).symm)).1,?_⟩,fun i t => (h i).trans (ite_eq_left t),?_,?_,?_⟩
  · intro i
    apply Balance.Detail.rolled (masked_good q e v t u s)
    change TrueDepth ((dark z μ).2 i.val)
    rw [h]
    split
    · exact t.valid i
    exact ⟨Iff.rfl,fun j w => False.elim (Nat.not_lt_zero _ w)⟩
  · intro i t
    unfold depthOf piles
    rw [h,ite_eq_right t]
    rfl
  · intro i j b t
    rw [v.groups i,b] at t
    exact (v.groups j).mpr t
  intro o c i x j w
  rw [a.count] at c
  have b := one_slot (i:=i) (j:=o) (k:=j) a.kept.taped (Nat.zero_le _) (by simpa using c) x w
  exact (a.keyed i b.1 j).mp b.2

namespace Clipped
variable (a : Clipped n z μ X)
include a

theorem live (h : i ∈ X) : depthOf (dark z μ) i = depthOf z i := by
  unfold depthOf piles
  rw [a.full i h]

theorem label (h : i ∈ X) (d : ℕ) :
    Level.label (dark z μ) i.val d = Level.label z i.val d := by
  unfold Level.label Level.depth
  rw [a.full i h]
  rfl

theorem active (v : o < (bundle z μ).1) (w : i ∈ Old.area n (bundle z μ) o) : i ∈ X := by
  by_contra! b
  have := a.tape.above_lt v w
  rw [a.void i b] at this
  omega

end Clipped
end NR53.Repair.Actual.Middle.Veil
