import NR15.Height.Family
import Mathlib.Data.Int.LeastGreatest
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Height

open NR53 NR53.Wedge NR53.Wedge.Spin Module
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {θ η : Option ℤ} {a b c l w u : ℤ} {i j k : I}
  {p q s : I → ℤ} {X Y : List I}
variable [DecidableEq I]
variable {x y z : Ext F (I → F)} {A : Form F (I → F)} {L : Set I} {v : I → F}
variable [Fintype I] {r : v j = 1}
open NR53.Skew
variable {α β : Structure I} {H : Form F (I → F)} {ρ π : I → ℤ}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {Z : List I}
variable {κ : Archive F I} {cut : ℕ → Option ℤ} {m n : ℕ}
variable {P : FamilyOut F I} {b₀ : Bool}
variable {K : Matrix I I F}
open Finset
variable {t k₁ k₂ : ℕ}
variable {S : Finset ℕ} {off : ℕ → ℤ}
variable {J : Type} {C : Finset J} {pieces : J → Finset ℕ} {times : J → ℕ → ℤ}

theorem bounds (κ : Archive F I) (S : Finset ℕ) (off : ℕ → ℤ) (a : ℤ) :
    0 ≤ hits κ S off a ∧ hits κ S off a ≤ S.card := by
  refine ⟨sum_nonneg (fun _ _ => (meet_bound ..).1),?_⟩
  apply le_trans (b:=∑ _ ∈ S, (1:ℤ)) (sum_le_sum (fun _ _ => (meet_bound ..).2))
  simp

theorem best (κ : Archive F I) (S : Finset ℕ) (off : ℕ → ℤ) :
    ∃ b, ∀ a, hits κ S off a ≤ hits κ S off b := by
  obtain ⟨v,⟨b,rfl⟩,e⟩ := Int.exists_greatest_of_bdd
    (P:=fun v => ∃ a, hits κ S off a = v)
    ⟨S.card,fun _ ⟨a,h⟩ => h ▸ (bounds κ S off a).2⟩ ⟨_,0,rfl⟩
  exact ⟨b,fun a => e _ ⟨a,rfl⟩⟩

def choice (κ : Archive F I) (S : Finset ℕ) (off : ℕ → ℤ) := (best κ S off).choose

/-- An accounting parameter only. It is absent from the shear program. -/
def surcharge (κ : Archive F I) (S : Finset ℕ) (off : ℕ → ℤ) :=
  (hits κ S off (choice κ S off) - 4).toNat

theorem covers (κ : Archive F I) (S : Finset ℕ) (off : ℕ → ℤ) (a : ℤ) :
    hits κ S off a ≤ 4 + (surcharge κ S off:ℤ) := by
  have k : hits κ S off a ≤ hits κ S off (choice κ S off) :=
    (best κ S off).choose_spec a
  unfold surcharge
  omega


end NR15.Height
