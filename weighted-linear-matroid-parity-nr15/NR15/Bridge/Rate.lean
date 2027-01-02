import NR15.Bridge.Price

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bridge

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
variable {J : Type} [DecidableEq J] [Fintype J]
  {H₀ : Form F (J → F)} {p₀ s₀ : J → ℤ}
  {f : (I → F) →ₗ[F] (J → F)} {Z₀ : List J}
  {B₀ : Ext F (J → F) ≃ₗ[F] Ext F (J → F)}

theorem scalar (a : Legal p₀ s₀ H₀) (b : Legal p s H) (h : Narrow f p p₀)
    (r : Space none p w x) (v : read H₀ H f Z₀ x ≠ 0) : 0 ≤ w + 5*weight p₀ Z₀ + 4 := by
  induction r with
  | zero => simp at v
  | @add x _ _ _ i j =>
    rw [map_add] at v
    by_cases e : read H₀ H f Z₀ x = 0
    · apply j; simpa [e] using v
    exact i e
  | scale c _ i => apply i; intro e; simp [e] at v
  | term' X _ _ k =>
    have := receive a b h v
    have := saving_bound none p X
    unfold Height.bill at k
    omega

theorem charge (e : Kept κ.Known b₀ m α π p s P B) (o : ∀ i, s i % 2 = 1)
    (a : Pick α X) (g : Chosen κ cut α X) (b : Blank α H) (d : Safe α B H ρ)
    (h : Legal p s H) (h₀ : Legal p₀ s₀ H₀) (n : Narrow f p p₀)
    (v : read H₀ H f Z₀ (raw B X) ≠ 0)
    (r : ∀ Y, Below α ρ X Y → read H₀ H f Z₀ (raw B Y) = 0) :
    score (beginAt κ) cut α m none ≤ 5*(weight π X + weight p₀ Z₀) + excess X + 8 := by
  obtain ⟨x,u⟩ := forest e o a g b d none
  have y : read H₀ H f Z₀ x ≠ 0 := (u.exact _ r).trans_ne v
  have k := scalar h₀ h n u.bound y
  unfold budget at k
  omega


end NR15.Bridge
