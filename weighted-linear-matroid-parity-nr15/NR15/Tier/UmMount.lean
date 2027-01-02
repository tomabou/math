import NR15.Tier.UlMount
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

structure Fallen (n : ℕ) (z : Cabinet F) (T : ℕ) (y : Cabinet F) (δ : Fin n → ℕ) : Prop where
  lines : ∃ r, Cursor z T (currentPin n y) (piles n y) r δ
  ready : reaches z T T δ
  valid : ∀ i : Fin n, TrueDepth (z.2 i.val)
  clear : Proper n y

namespace Fallen
variable (v : Fallen n z T y δ)
include v

theorem bound (i : Fin n) : δ i ≤ depthOf z i := by
  obtain ⟨r,h⟩ := v.lines
  exact h.bounded i

theorem height (i : Fin n) : depthOf y i = depthOf z i - δ i := by
  obtain ⟨r,h⟩ := v.lines
  unfold depthOf
  rw [h.past,Level.past_depth]
  rfl

theorem names (i : Fin n) (d : ℕ) :
    Level.label y i.val d = Level.label z i.val (δ i + d) := by
  obtain ⟨r,h⟩ := v.lines
  cases d with
  | zero => exact (v.clear i).trans (h.label i)
  | succ d =>
    rw [Level.label,ite_eq_right (Nat.succ_ne_zero _),Level.label,ite_eq_right (by omega)]
    have t : (y.2 i.val).2.2 = (z.2 i.val).2.2 := by
      change (piles n y i).2.2 = _
      rw [h.past,Level.past_data]
    rw [t,show Level.depth y i.val = Level.depth z i.val - δ i from v.height i,Nat.sub_sub]

theorem back (i : Fin n) : (piles n y i).2.2 = (piles n z i).2.2 := by
  obtain ⟨r,h⟩ := v.lines
  rw [h.past,Level.past_data]
  rfl

theorem duration (i : Fin n) (d : ℕ) :
    lengthAt (y.2 i.val) d = lengthAt (z.2 i.val) (δ i + d) := by
  obtain ⟨r,h⟩ := v.lines
  cases d with
  | zero =>
    rw [Nat.add_zero,length_past z]
    exact congrArg Prod.fst (h.past i)
  | succ d =>
    rw [lengthAt,ite_eq_right (Nat.succ_ne_zero _),lengthAt,ite_eq_right (by omega)]
    rw [show (y.2 i.val).2.2 = (z.2 i.val).2.2 from v.back i,
        show (y.2 i.val).2.1 = (z.2 i.val).2.1 - δ i from v.height i,Nat.sub_sub]

theorem synchronized (h : currentPin n y i = currentPin n y j) : δ i = δ j := by
  obtain ⟨r,t⟩ := v.lines
  exact (t.common i j h).2.1

theorem retained (a : Charted n κ χ z) (u : k < κ.1)
    (x : i ∈ Old.area n κ k) (w : j ∈ Old.area n κ k) (l : δ i ≤ aboveSlot κ i k) :
    δ i = δ j ∧ currentPin n y i = currentPin n y j := by
  obtain ⟨r,h⟩ := v.lines
  have k₁ : δ i ≤ δ j := by
    refine reached v.ready (v.valid j) ⟨l.trans ?_,?_⟩
    · rw [a.same_count u x w];exact (a.above_lt u w).le
    rw [← a.paths u x w (Nat.le_succ_of_le l)]
    have := h.remaining i;omega
  have k₂ : δ j ≤ δ i := by
    by_contra! d
    have s : δ i + 1 ≤ δ i := by
      refine reached v.ready (v.valid i) ⟨lt_of_le_of_lt l (a.above_lt u x),?_⟩
      rw [a.paths u x w (Nat.succ_le_succ l)]
      exact (path_mono _ d).trans (by have := h.remaining j;omega)
    omega
  have t := k₁.antisymm k₂
  refine ⟨t,Fin.ext ?_⟩
  rw [h.label,h.label,← t]
  exact (a.ancestor u x w l).1

end Fallen
end NR53.Repair.Actual.Middle.Veil
