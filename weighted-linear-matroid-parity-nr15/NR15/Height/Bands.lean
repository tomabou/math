import NR15.Height.Peak
import NR15.Shear.Cost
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

def band (κ : Archive F I) (off : ℕ → ℤ) (i : ℕ) :=
  (beginAt κ i + off i, beginAt κ i + off i + 2*lengthAt κ i)

def marked (κ : Archive F I) (S : Finset ℕ) (off : ℕ → ℤ) (a : ℤ) :=
  S.filter fun i => Shear.hit (band κ off i) a

theorem card_marked (κ : Archive F I) (S : Finset ℕ) (off : ℕ → ℤ) (a : ℤ) :
    #(marked κ S off a) ≤ 4 + surcharge κ S off := by
  have m : hits κ S off a = (#(marked κ S off a):ℤ) := by
    have r (i : ℕ) : call κ off a i =
        (if Shear.hit (band κ off i) a then (1:ℤ) else 0) := by
      rw [call,meet,band]
      simp only [Shear.hit, Bool.and_eq_true,decide_eq_true_eq]
      omega
    simp only [hits,r,← sum_filter,sum_const,nsmul_eq_mul,mul_one,marked]
  have e := covers κ S off a
  omega

variable {x₀ : Shear.Chart F} {U : Finset ℕ} {g : ℕ → ℕ}

/-- A subsequence may include exceptions: these are charged
individually to openings or unmarked creations. -/
structure From (x : Shear.Chart F) (κ : Archive F I) (S : Finset ℕ) (off : ℕ → ℤ)
    (U : Finset ℕ) (g : ℕ → ℕ) : Prop where
  maps : ∀ i < Shear.len x, i ∉ U → g i ∈ S
  band_eq : ∀ i < Shear.len x, i ∉ U → Shear.bands x i = band κ off (g i)
  inj : Set.InjOn g (↑(range (Shear.len x) \ U))

theorem From.depth (u : From x₀ κ S off U g) (a : ℤ) :
    #(Shear.load x₀ a) ≤ 4 + (surcharge κ S off + #U) := by
  have h : #(Shear.load x₀ a \ U) ≤ #(marked κ S off a) := by
    apply card_le_card_of_injOn g
    · intro i m
      obtain ⟨v,e⟩ := mem_sdiff.mp m
      obtain ⟨b,w⟩ := Windows.mem_group.mp v
      rw [u.band_eq i b e] at w
      exact mem_filter.mpr ⟨u.maps i b e,w⟩
    · exact u.inj.mono fun i m => mem_sdiff.mpr
        ⟨mem_range.mpr (Windows.mem_group.mp (mem_sdiff.mp m).1).1,(mem_sdiff.mp m).2⟩
  have b := card_marked κ S off a
  have t : #(Shear.load x₀ a) ≤ #(Shear.load x₀ a \ U) + #U := card_le_card_sdiff_add_card
  omega


end NR15.Height
