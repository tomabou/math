import NR15.Height.Prices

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

theorem nested (e : Kept κ.Known b₀ m α π p s P B)
    (a : m ≤ k₁) (d : k₁ ≤ k₂) (b : k₂ < m+α.nodes)
    (v₁ : κ.zone k₁ i) (v₂ : κ.zone k₂ i) (w : κ.zone k₁ j) :
    κ.zone k₂ j := by
  induction e with
  | void | pair => simp [Structure.nodes] at b; omega
  | @merge m α β _ _ _ _ _ _ _ f g y h u =>
    simp only [Structure.nodes] at b
    rcases lt_or_ge k₁ (m+α.nodes) with l|l
    · rcases lt_or_ge k₂ (m+α.nodes) with r|r
      · exact h a r
      exact (Set.disjoint_left.mp y (zone_sub f a l v₁)
        (zone_sub g r (by omega) v₂)).elim
    · exact u l (by omega)
  | @raise m α _ _ _ _ _ _ _ _ _ _ f _ _ _ _ _ _ _ _ _ k h =>
    simp only [Structure.nodes] at b
    rcases lt_or_ge k₂ (m+α.nodes) with r|r
    · exact h a r
    have u : k₂ = m+α.nodes := by omega
    rw [u]
    by_cases l : k₁ = m+α.nodes
    · rwa [l] at w
    exact (k.area j).mpr (zone_sub f a (by omega) w)
  | adjust _ _ _ h => exact h a b

theorem Edge.after (e : Kept κ.Known b₀ 0 α π p s P B) (h : κ.count = α.nodes)
    (d : Edge κ m n) (w : κ.zone m j) : After κ j (m+1) n := by
  obtain ⟨i,v,a,b,u,t⟩ := d
  refine ⟨a,b,nested e (by omega) (by omega) (by omega) v u w,?_⟩
  exact fun k l r z => t k l r (nested e (by omega) (by omega) (by omega) w z v)


end NR15.Height
