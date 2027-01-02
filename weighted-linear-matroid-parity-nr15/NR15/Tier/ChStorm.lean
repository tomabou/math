import NR15.Tier.BsStorm
import NR15.Visible.Restore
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


open NR53.Branched.Rescan
namespace Pinnacle.Express
open NR53.Wedge.Spin.Deferred.Nested.Cut
variable {i₀ j₀ : Fin n} {N H a : ℕ} {Δ : Set (Fin n)}


/-- Duration of skipped slots on the path through a given axis. -/
def due (n : ℕ) [NeZero n] (κ : Replace.Packet F) (gate : Set (Fin n) → Prop) (i : Fin n) :=
  ∑ k ∈ Finset.range κ.1, if i ∈ Old.area n κ k ∧ ¬ gate (Old.area n κ k) then
    (κ.2.1.2 k).2.2.2.1.toNat else 0

variable {gate : Set (Fin n) → Prop}

theorem gate_pass (u : Charted n κ χ z)
    (v : Fallen n z T y δ) (p : due n κ gate i ≤ T)
    (c : ∀ o < κ.1, i ∈ Old.area n κ o → aboveSlot κ i o ≤ aboveSlot κ i k →
      ¬ gate (Old.area n κ o))
    (r : k < κ.1) (h : i ∈ Old.area n κ k) :
    aboveSlot κ i k < δ i := by
  refine reached v.ready (v.valid i) (m:=aboveSlot κ i k+1)
    ⟨u.above_lt r h,le_trans ?_ p⟩
  have e (d : ℕ) (l : d ∈ Finset.range (aboveSlot κ i k+1)) :
      ∃ o, o < κ.1 ∧ i ∈ Old.area n κ o ∧ d = aboveSlot κ i o :=
    u.reverse_event ((mem_range.mp l).trans_le (u.above_lt r h))
  choose! f hf using e
  unfold due pathLength
  apply Finset.sum_le_sum_of_injOn f
  · intro a h b g t
    exact (hf a h).2.2.trans ((congrArg (aboveSlot κ i) t).trans (hf b g).2.2.symm)
  · exact image_subset_iff.mpr fun a h => mem_range.mpr (hf a h).1
  · intro a b
    obtain ⟨s,t,r⟩ := hf a b
    have m := c (f a) s t (r ▸ Nat.le_of_lt_succ (mem_range.mp b))
    rw [ite_eq_left (And.intro t m)]
    exact le_of_eq ((congrArg (Branched.Rescan.Period.lengthAt (z.2 i.val)) r).trans (u.duration_at s t))
  exact fun _ _ _ => Nat.zero_le _

end Pinnacle.Express
end NR53.Repair.Actual.Middle.Veil

