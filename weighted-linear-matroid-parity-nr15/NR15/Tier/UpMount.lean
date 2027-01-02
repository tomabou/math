import NR15.Tier.UoMount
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

namespace Fallen
variable (a : Charted n κ χ z) (v : Fallen n z T y δ) (s : Clipped n y μ X)
include a v s

theorem down (u : k < κ.1) (x : i ∈ Old.area n κ k)
    (d : δ i ≤ aboveSlot κ i k) (g : i ∈ X) : ∃ o, Mount n κ (bundle y μ) k o := by
  have e : aboveSlot κ i k - δ i < depthOf (dark y μ) i := by
    rw [s.live g,v.height]
    have := a.above_lt u x
    omega
  obtain ⟨o,b,w,h⟩ := s.tape.reverse_event e
  exact ⟨o,v.overlap a s u x b w (by omega)⟩

theorem up (b : o < (bundle y μ).1) (w : i ∈ Old.area n (bundle y μ) o) :
    ∃ k, Mount n κ (bundle y μ) k o ∧ aboveSlot κ i k = δ i + aboveSlot (bundle y μ) i o := by
  have e : δ i + aboveSlot (bundle y μ) i o < depthOf z i := by
    have e := s.tape.above_lt b w
    rw [s.live (s.active b w),v.height] at e
    omega
  obtain ⟨k,u,x,h⟩ := a.reverse_event e
  exact ⟨k,v.overlap a s u x b w h.symm,h.symm⟩

theorem lower (o : ℕ) (b : o < (bundle y μ).1) : ∃ k, Mount n κ (bundle y μ) k o := by
  obtain ⟨k,m,_⟩ := v.up a s b (s.tape.tape.pivot _ b)
  exact ⟨k,m⟩

end Fallen
end NR53.Repair.Actual.Middle.Veil
