import NR15.Tier.VhMount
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

namespace Prefixes
open Branched.Reduce Branched.Reduce.Peel NR53.Repair.Actual.Middle.Veil.Release
variable {χ₁ : Fin n → Bool} {T : ℕ} {ν : Fin n → Prop} {d₀ : Fin n → ℕ}


open NR15.Filtered

structure Transfer (κ κ' : Replace.Packet F) (ν : Fin n → Prop) (d₀ : Fin n → ℕ)
    [NeZero n] (M : ℕ) (G : Matrix (Fin n) (Fin n) F) : Prop where
  old : Refit.Cover κ d₀ ν M
  fresh : Refit.Cover κ' d₀ ν M
  move : ∀ K : Matrix (Fin n) (Fin n) F,
    Slice.through κ' (fun _ => True) (Repair.transport G K) κ'.1 =
      Repair.transport (chain (Reel.step n κ') (Reel.flagged κ' ν) κ'.1)⁻¹
      (Repair.transport (chain (Reel.step n κ') (Refit.Near κ' d₀ ν) κ'.1)⁻¹
      (Repair.transport G
      (Repair.transport (chain (Reel.step n κ) (Refit.Near κ d₀ ν) κ.1)
      (Repair.transport (chain (Reel.step n κ) (Reel.flagged κ ν) κ.1)
      (Slice.through κ (fun _ => True) K κ.1)))))

end Prefixes
end NR53.Repair.Actual.Middle.Veil
