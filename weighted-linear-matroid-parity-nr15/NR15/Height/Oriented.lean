import NR15.Height.Rates
import NR15.Shear.Use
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

def pos (e : Bool) (d t : ℕ) : ℕ := if e then d-(t+1) else t
def clock (e : Bool) (d t : ℕ) : ℕ := if e then d-t else t

theorem pos_lt (e : Bool) (h : t < d) : pos e d t < d := by
  unfold pos; split <;> omega

structure Oriented (κ : Archive F I) (g : ℕ → ℕ) (off : ℕ → ℤ)
    (x : Shear.Chart F) (e : Bool) (f : ℕ → I) : Prop extends Shear.Regular x where
  rope : Rope κ g (Shear.len x) off
  same : ∀ t < Shear.len x, Shear.bands x t = band κ off (g (pos e (Shear.len x) t))
  pivot : ∀ t < Shear.len x, ∀ i < Shear.size x,
    (κ.flags (g (pos e (Shear.len x) t))).1 = (κ.axes (f i)).val → Shear.tip x t = i
  support : ∀ t < Shear.len x, ∀ i < Shear.size x, Shear.coef x i t ≠ 0 →
    κ.col (g (pos e (Shear.len x) t)) (f i) ≠ 0

theorem Oriented.depth (z : Oriented κ g off x₀ e₀ f₀) (a : ℤ) :
    #(Shear.load x₀ a) ≤ 4 + surcharge κ (slots g (Shear.len x₀)) off := by
  have m : From x₀ κ (slots g (Shear.len x₀)) off ∅ (fun t => g (pos e₀ (Shear.len x₀) t)) := by
    refine ⟨fun t h _ => mem_image_of_mem _ (mem_range.mpr (pos_lt _ h)),
      fun t h _ => z.same t h,?_⟩
    intro i h j k d
    have u := mem_range.mp (mem_sdiff.mp h).1
    have v := mem_range.mp (mem_sdiff.mp k).1
    have w := z.rope.inj (mem_range.mpr (pos_lt _ u)) (mem_range.mpr (pos_lt _ v)) d
    unfold pos at w
    split at w <;> omega
  simpa using m.depth a


end NR15.Height
