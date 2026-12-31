import NR53.WideLabUpperFactor

/-! D.2. Keep the actual corrected inputs and the identity leaves together until their tight spans have been compared. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
namespace Upper
variable {c d₀ : Upper I} {ρ ρ' φ φ' : I → I}
variable {W : List I} {H K : Form F (I → F)} {Δ : Set I}
variable {J₀ J₁ C : Form F (I → F)} {R₀ R₁ : FamilyOut F I}

def baked (H : Form F V) (A₁ : Op) := (pairing H).trans A₁

theorem baked_apply (z : D) : baked H A₁ z = A₁ (H.C z) := rfl

structure Refined (r : Bool) (c : Upper I) (ρ : I → I) (π p s : I → ℤ)
    (P₀ P₁ : FamilyOut F I) (B : Op) (H : Form F V) : Prop where
  tree : Clean r c ρ π p s P₁ B
  residue : Residue c π s H
  sound : ValidAt c.zone P₀ p s
  reads : Reads c ρ π s P₀ (baked H B)
  span : generatedBy P₀ = generatedBy P₁

theorem Refined.confined (a : Refined r c ρ π p s P₀ P₁ B H) :
    Confined (baked H B) c.zone :=
  a.residue.confined.thenOp a.tree.build.confined

theorem Refined.adjust (a : Refined r c ρ π p s P₀ P₁ B H) (o : ∀ i, s i % 2 = 1)
    (e : ∀ i ∈ c.zone, π i = π' i ∧ p i = q i ∧ s i = t i ∧ ρ i = ρ' i) :
    Refined r c ρ' π' q t P₀ P₁ B H :=
  ⟨.adjust a.tree o e,a.residue.reassign (fun i h => ⟨(e i h).1,(e i h).2.2.1⟩),
    a.sound.reassign (fun i h => ⟨(e i h).2.1,(e i h).2.2.1⟩),
    a.reads.retune (fun i h => ⟨(e i h).1,(e i h).2.2⟩),a.span⟩

/-! D.2. Absorb local contacts in either child before recombining the corrected operator. Both orderings give the same operator on all inputs. -/
theorem add_pairing (H K : Form F V) :
    pairing (H.plus K) = (pairing H).trans (pairing K) := by
  apply LinearEquiv.ext
  intro z
  rw [pairing_apply,LinearEquiv.trans_apply,pairing_apply,pairing_apply,← Form.combine]

theorem meet (a : Confined B c.zone) (b : Confined (pairing K) d₀.zone)
    (e : Disjoint c.zone d₀.zone) :
    baked (H.plus K) (B.trans E) = (baked H B).trans (baked K E) := by
  unfold baked
  rw [add_pairing]
  apply LinearEquiv.ext
  intro z
  simp only [LinearEquiv.trans_apply,a.commute e b.inside b.remote]

theorem combine_same (a : generatedBy P₀ = generatedBy P₁)
    (b : generatedBy Q₀ = generatedBy Q₁) :
    generatedBy (combine P₀ Q₀) = generatedBy (combine P₁ Q₁) := by
  have i (X : Submodule F D) : X.map (LinearEquiv.refl F D).toLinearMap = X :=
    Submodule.map_id _
  exact (i _).symm.trans (combine_map ((i _).trans a) ((i _).trans b)
    (G:=LinearEquiv.refl F D) (fun _ _ _ _ => rfl))

end Upper

end NR53.Wedge.Spin.Deferred
