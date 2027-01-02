import NR53.WideLabUpperWaveAddress

/-! The transported hidden mask still names precisely the cuts. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Crop
open Matrix Finset Module Skew
open scoped Classical
variable {F I J : Type} [Field F]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {e : J ↪ I}
  {i j k : J} {a b : I} {L : Set I} {M : Set J} {r : Bool} {w d l : ℤ}
  {p s π u t q : I → ℤ} {v : I → F} {h : v (e j) = 1}
  {H A K : Form F (I → F)} {P₀ P₁ : FamilyOut F I} {Q₀ Q₁ : FamilyOut F J}
  {B B' : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {G G' : Ext F (J → F) ≃ₗ[F] Ext F (J → F)}
  {α β : Structure I} {α' β' : Structure J}
  {x y : Ext F (I → F)} {z z' : Ext F (J → F)}
  {κ : Archive F I} {φ : Archive F J} {o m : ℕ}
local notation "V" => I → F
local notation "W" => J → F
local notation "D" => Ext F (I → F)
local notation "E" => Ext F (J → F)
open NR53.Wedge.Spin.Deferred
variable {c d₀ : Upper I} {c' d₀' : Upper J} {ρ : I → I} {ν : J → J}

theorem UpperFrame.hidden (w : UpperFrame e c c') :
    i ∈ c'.hidden ↔ e i ∈ c.hidden := by
  induction w with
  | real => exact Iff.rfl
  | cut _ d => exact d.mem
  | merge _ _ a b => exact or_congr a b
  | rise _ _ a => exact a

end NR53.Wedge.Spin.Crop
