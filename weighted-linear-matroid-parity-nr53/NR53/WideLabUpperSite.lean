import NR53.WideLabUpperReversal

/-! D.2. Each cut names exactly one class of internal contacts, throughout an upper reversal. -/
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

def Site (l : ℤ) (α : Structure I) : Upper I → Prop
  | .real _ => False
  | .cut m β => m = l ∧ β = α
  | .merge c d => Site l α c ∨ Site l α d
  | .rise _ c => Site l α c

theorem Site.below (e : c.Site l α) : α.zone ⊆ c.hidden := by
  induction c with
  | real => exact False.elim e
  | cut =>
    obtain ⟨_,rfl⟩ := e
    exact Set.Subset.refl _
  | merge _ _ a b =>
    exact Or.elim e (fun k => Set.Subset.trans (a k) Set.subset_union_left)
      (fun k => Set.Subset.trans (b k) Set.subset_union_right)
  | rise _ _ a => exact a e

theorem Site.zone (e : c.Site l α) : α.zone ⊆ c.zone := e.below.trans c.hidden_subset

theorem Site.changed (e : c.Site l α) (m : c.Changed ρ ρ' Z) :
    ∃ j ∈ α.zone, ∃ k ∈ α.zone, ∀ i ∈ α.zone,
      ρ i = j ∧ ρ' i = k ∧ (i ∈ Z ↔ j ≠ k ∧ (i = j ∨ i = k)) := by
  induction c with
  | real => exact False.elim e
  | cut =>
    obtain ⟨_,rfl⟩ := e
    exact m
  | merge _ _ a b =>
    rw [Changed] at m
    exact Or.elim e (fun u => a u m.1) (fun u => b u m.2)
  | rise _ _ a => exact a e m

def Separate : Upper I → Prop
  | .real _ | .cut .. => True
  | .merge c d => c.Separate ∧ d.Separate ∧ Disjoint c.zone d.zone
  | .rise _ c => c.Separate

theorem Build.separate (a : Build r c ρ π p s P₀ A₀) : c.Separate := by
  induction a with
  | real | cut => trivial
  | merge _ _ d h k => exact ⟨h,k,d⟩
  | raise _ _ _ _ _ _ _ _ _ k => exact k
  | adjust _ _ _ k => exact k

theorem Site.inside (e : c.Site l α) (d : c.Separate) (u : i ∈ α.zone) :
    c.internal i j ↔ j ∈ α.zone := by
  induction c with
  | real => exact False.elim e
  | cut =>
    obtain ⟨_,rfl⟩ := e
    exact ⟨And.right,And.intro u⟩
  | merge a b h k =>
    rw [Separate] at d
    rw [internal]
    rcases e with t|t
    · rw [h t d.1]
      exact ⟨Or.rec id (fun w => False.elim
        (Set.disjoint_left.mp d.2.2 (t.zone u) w.members.1)),Or.inl⟩
    rw [k t d.2.1]
    exact ⟨Or.rec (fun w => False.elim
      (Set.disjoint_left.mp d.2.2 w.members.1 (t.zone u))) id,Or.inr⟩
  | rise _ _ a => exact a e d

theorem Site.positive (e : c.Site l α) (a : Build r c ρ π p s P₀ A₀) : 0 < l := by
  induction a with
  | real => exact False.elim e
  | cut h =>
    obtain ⟨rfl,_⟩ := e
    exact h
  | merge _ _ _ h k => exact Or.elim e h k
  | raise _ _ _ _ _ _ _ _ _ k => exact k e
  | adjust _ _ _ k => exact k e

end Upper
end NR53.Wedge.Spin.Deferred
