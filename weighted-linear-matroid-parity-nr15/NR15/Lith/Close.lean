import NR15.Lith.Path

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

def Damp (f : D →ₗ[F] F) (L : Set I) (p s : I → ℤ) (B : Op) :=
  ∀ x, OnAxes L x → ∀ w b y, w ≤ 0 → b % 2 = 0 → Exposure p s w b (B x) y → f x = 0

theorem damp (r : v j = 1)
    (u : Quiet f (.stretchBy l α) π (stretch p j l) s
      (B.trans (liftAt A j v r)) [])
    (a : Legal p s A) (g : Allowed p s j v)
    (o : ∀ i, s i % 2 = 1) (e : 0 < l) (t : j ∈ α.zone)
    (l₀ : Tested f (.stretchBy l α) π)
    (d : Built b₀ (.stretchBy l α) π (stretch p j l) s (installed P p A j v)
      (B.trans (liftAt A j v r)))
    (c : Confined B α.zone)
    (m : Realizes (stretch p j l) s (installed P p A j v) (stars F j α.zone)) :
    Damp f α.zone p s B := by
  intro x x₀ w b y y₀ b₀ h
  have z := support_of_exposure h (c.inside (Set.Subset.refl _) x₀)
  exact u.pass l₀ d m x₀ (lifted a g h o b₀ e)
    (localized t ((z.contract (exactForm p A)).shear
      (k:=fun _ => j) (rebase_axis j (atPrice p j v)) (fun _ _ => t))) y₀ b₀


end NR15.Lith
