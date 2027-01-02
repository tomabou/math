import NR15.Lith.Watch

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Lith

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

open NR15.Height
variable {f : Ext F (I → F) →ₗ[F] F} {w' b' : ℤ} {y' : Ext F (I → F)}
variable {d : Ext F (I → F) →ₗ[F] F} {Q : FamilyOut F I}

theorem Watch.low (r : v j = 1) (u : Watch f d (.stretchBy l α) π (stretch p j l) s
      (B.trans (liftAt A j v r)) X) (a : Legal p s A) (g : Allowed p s j v)
    (o : ∀ i, s i % 2 = 1) (e : 0 < l) :
    Watch f d α π p s B X :=
  ⟨u.old.low r a g o e,u.post.low r a g o e,fun Y m => u.test Y m.high⟩

theorem Watch.adjust {π' s' : I → ℤ} (u : Watch f d α π' q s' B X)
    (o : Confined B α.zone) (r : Pick α X)
    (h : ∀ i ∈ α.zone, π i = π' i ∧ p i = q i ∧ s i = s' i) :
    Watch f d α π p s B X := by
  refine ⟨u.old.adjust o (no_pick _) h,u.post.adjust o r h,?_⟩
  intro Z m x k
  apply u.test _ m x
  rw [← Rule.reweight _ π π' (fun i l => (h i (m.belongs i l)).1)]
  exact k

end NR15.Lith
