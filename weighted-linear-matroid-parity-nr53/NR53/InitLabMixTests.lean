import NR53.InitLabMixFee

/-! Terminal predicates may be combined pointwise over the real pairs of a mixed recording. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Mixed
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold NR53.Wedge.Spin.Deferred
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
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ ρ' : I → I}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}
open scoped Classical
variable {v' : I → F} {l' : ℤ} {h' : v' j = 1} {o : ℕ}
variable {a b c : Slip F I} {xs ys zs : List (Slip F I)}

variable {A₂ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {d₀ d₁ d₂ d₃ : Upper I} {κ : Archive F I}

variable {R₀ R₁ R₂ : I → I → Prop}
  {L₀ L₁ : ℤ → Structure I → Prop}

theorem pair_imp (p : α.Pairs R₀) (q : α.Pairs R₁)
    (f : ∀ i j, R₀ i j → R₁ i j → R₂ i j) : α.Pairs R₂ := by
  induction α with
  | void => trivial
  | pair => exact f _ _ p q
  | merge _ _ a b => exact ⟨a p.1 q.1,b p.2 q.2⟩
  | stretchBy _ _ a => exact a p q

theorem transfer (p : Tests R₀ L₀ d₀) (q : OnPairs R₁ d₀)
    (f : ∀ i j, R₀ i j → R₁ i j → R₂ i j)
    (t : ∀ l α, α.zone ⊆ d₀.hidden → L₀ l α → L₁ l α) :
    Tests R₂ L₁ d₀ := by
  induction d₀ with
  | real α => exact pair_imp (α:=α) p q f
  | cut => exact t _ _ (Set.Subset.refl _) p
  | merge _ _ a b =>
    exact ⟨a p.1 q.1 (fun l α e => t l α (e.trans Set.subset_union_left)),
      b p.2 q.2 (fun l α e => t l α (e.trans Set.subset_union_right))⟩
  | rise _ _ a => exact a p q t

theorem Logbook.separate (g : Logbook xs d₀ ρ π p s P₀ A₀) :
    OnPairs (fun i j => i ≠ j) d₀ := by
  induction g with
  | void | cut => trivial
  | pair d => exact d.symm
  | merge _ _ _ _ _ a b => exact ⟨a,b⟩
  | raise _ _ _ _ _ _ _ _ _ a => exact a
  | adjust _ _ _ a => exact a

end NR53.Wedge.Spin.Deferred.Mixed
