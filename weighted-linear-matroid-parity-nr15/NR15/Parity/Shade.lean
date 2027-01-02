import NR15.Bridge.Price

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Parity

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

open NR15.Height
variable {c₁ c₂ : I → I} {f : (I → F) →ₗ[F] (I → F)}
variable {T U : List I}


/-- Parity agreement on every union of classes, encoded by its integer tests. -/
def Same (c : I → I) (X Y : List I) :=
  ∀ s : I → ℤ, (∀ i j, c i = c j → s i = s j) → weight s X % 2 = weight s Y % 2

theorem Same.rfl (c : I → I) (X : List I) : Same c X X := fun _ _ => Eq.refl _

theorem Same.trans (h : Same c₁ X Y) (k : Same c₁ Y Z) : Same c₁ X Z :=
  fun s u => (h s u).trans (k s u)

theorem Same.link (h : Same c₁ X Y) (k : Same c₁ T U) : Same c₁ (X ++ T) (Y ++ U) := by
  intro s f
  have g := h s f
  have r := k s f
  simp only [weight,List.map_append,List.sum_append] at *
  omega

theorem Same.pass (h : Same c₁ X Y) (a : c₁ i = c₁ j) : Same c₁ (i::X) (j::Y) := by
  intro s f
  rw [weight_cons,weight_cons,f _ _ a]
  have := h s f
  omega

theorem Same.up (h : Same c₁ X Y) (a : ∀ i j, c₁ i = c₁ j → c₂ i = c₂ j) :
    Same c₂ X Y := fun s f => h s (fun i j e => f i j (a i j e))

theorem Same.swap (c : I → I) (i j : I) (X : List I) : Same c (i::j::X) (j::i::X) := by
  intro s _
  simp only [weight_cons]
  omega

theorem Same.drop (a : c₁ i = c₁ j) (X : List I) : Same c₁ X (i::j::X) := by
  intro s f
  rw [weight_cons,weight_cons,f _ _ a]
  omega

/-- Words with a prescribed parity vector and an upper bound on five times their price. -/
inductive Span (c : I → I) (p : I → ℤ) (w : ℤ) (T : List I) : Ext F (I → F) → Prop
  | zero : Span c p w T 0
  | add {x y : D} : Span c p w T x → Span c p w T y → Span c p w T (x+y)
  | scale {x : D} (d : F) : Span c p w T x → Span c p w T (d • x)
  | atom (X : List I) : X.Nodup → Same c X T → 5*weight p X ≤ w →
      Span c p w T (term F X)

theorem Span.single (F : Type) [Field F] (e : Same c₁ X T) (b : 5*weight p X ≤ w) :
    Span c₁ p w T (term F X) := by
  by_cases d : X.Nodup
  · exact .atom X d e b
  rw [repeat_zero F d]
  exact .zero


end NR15.Parity
