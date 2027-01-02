import NR15.Height.Oriented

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
variable {g : ℕ → ℕ} {d : ℕ}
variable {x₀ : Shear.Chart F} {e₀ : Bool} {f₀ : ℕ → I}

theorem Oriented.loose (u : Kept κ.Known true 0 α π p s P B)
    (h : κ.count = α.nodes) (z : Oriented κ g off x₀ e₀ f₀) :
    Shear.Loose x₀ (fun t i =>
      track κ g (Shear.len x₀) off p (clock e₀ (Shear.len x₀) t) (f₀ i)) := by
  have s : ∀ t < Shear.len x₀, ∀ i < Shear.size x₀, Shear.tip x₀ t ≠ i →
      track κ g (Shear.len x₀) off p (pos e₀ (Shear.len x₀) t+1) (f₀ i) =
      track κ g (Shear.len x₀) off p (pos e₀ (Shear.len x₀) t) (f₀ i) :=
    fun t a i b y => track_same u h z.rope (pos_lt _ a) (fun e => y (z.pivot t a i b e))
  constructor
  · intro t a i b y
    have f := s t a i b y
    cases e₀
    · exact f
    · change track κ g _ off p (Shear.len x₀-(t+1)) _ =
        track κ g _ off p (Shear.len x₀-t) _
      rw [show Shear.len x₀-t = Shear.len x₀-(t+1)+1 by omega]
      exact f.symm
  · intro t a i b y
    have v := track_hit u h z.rope (pos_lt e₀ a) (z.support t a i b y)
    rw [z.same t a]
    have w := s t a i b (fun r => y (r ▸ z.diag _ a))
    cases e₀
    · exact v
    · rw [show clock true (Shear.len x₀) t = pos true (Shear.len x₀) t+1 by
        simp [clock,pos]; omega,w]
      exact v

theorem Oriented.fits (u : Kept κ.Known true 0 α π p s P B)
    (h : κ.count = α.nodes) (z : Oriented κ g off x₀ e₀ f₀)
    (e : 0 < Shear.limit x₀) (a : Shear.len x₀ ≤ Shear.limit x₀)
    (w : min (Shear.cols x₀) (Shear.size x₀) ≤ Shear.limit x₀ * Shear.limit x₀)
    (b : Shear.cols x₀ ≤ n) (r : Shear.size x₀ ≤ n) :
    Shear.Fits x₀ n 4 (surcharge κ (slots g (Shear.len x₀)) off) :=
  ⟨z.toRegular,⟨_,z.loose u h⟩,z.depth,e,a,w,b,r⟩


end NR15.Height
