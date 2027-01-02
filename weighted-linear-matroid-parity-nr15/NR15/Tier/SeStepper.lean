import NR15.Tier.SdMask
import NR15.Compact.Match
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Spur
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d o i₀ j₀ q c u v : ℕ} [NeZero n]
  {i j : Fin n} {x : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {N H Q : ℕ} {m : Mem Bool} {Z : List (Fin n)}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ

variable {y : Schedule}

variable {e : Bool} {X Y : Grid F}
open NR53.Skew NR15.Handoff

variable {s : Ids} {w : Mem ℤ}
local notation "χ₀" => frame κ w s H a b e X
local notation "iAt" => cursor s e


def ray (κ : Replace.Packet F) (w : Mem ℤ) (s : Ids)
    (H a b t : ℕ) (e : Bool) (X : Grid F) :=
  Compact.output (directory κ a t) (frame κ w s H a b e X)

namespace Panel
variable (p : Panel n d a κ s)
include p

theorem moved (r : k < s.1) (l₀ : Table a b K Y) :
    Table a b (drive e (Reel.step n κ (iAt k)) * K) (Shear.move (χ₀) k Y) := by
  intro i j f g
  obtain ⟨v₀,h⟩ := p.access e r
  rw [Shear.move,l₀ i j f g,h.action v₀,value _ _ f r]
  by_cases c : gain e (raw κ (iAt k) i.val) = 0
  · rw [c,zero_mul,zero_mul]
  have w₀ := h.retained v₀ p.kind f c
  rw [exact_seat r w₀ h,l₀ _ j w₀ g]

theorem acted (z : Table a b K X) :
    Table a b (drive e (series (fun j => Reel.step n κ (s.2 j)) s.1) * K)
      (Shear.step (χ₀) s.1) := by
  exact driven (V:=Shear.step (χ₀)) z fun _ v _ f => p.moved v f

theorem sent (v₀ : Table a b K X)
    (l₀ : ∀ j < s.1, Old.area n κ (s.2 j) ⊆ Old.area n κ t)
    (z : Shear.Fits (χ₀) N 4 Q) :
    Table a b (drive e (series (fun j => Reel.step n κ (s.2 j)) s.1) * K)
      (ray κ w s H a b t e X) := by
  intro i j v h
  rw [ray,(p.closed l₀).result z v h,Shear.apply_spec z v h]
  exact p.acted v₀ i j v h

end Panel
end NR15.Spur

