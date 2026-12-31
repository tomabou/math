import NR53.WideLabTrialReplay

/-! An interval-wise implication on local checks suffices to relabel a full tape. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Crop
open Matrix Finset Module Skew
open scoped Classical
variable {F I J : Type} [Field F]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {e : J ↪ I}
  {i j k : J} {a b : I} {L : Set I} {M : Set J} {r : Bool} {w d l : ℤ}
  {p s π u t q : I → ℤ} {v : I → F} {h : v (e j) = 1}
  {H A K : Form F (I → F)} {P₀ P₁ : FamilyOut F I} {Q₀ Q₁ : FamilyOut F J}
  {B B' : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {G G' : Ext F (J → F) ≃ₗ[F] Ext F (J → F)}
  {α β : Structure I} {α' β' : Structure J}
  {x y : Ext F (I → F)} {z z' : Ext F (J → F)}
  {κ : Archive F I} {φ : Archive F J} {o m : ℕ}
local notation "V" => I → F
local notation "W" => J → F
local notation "D" => Ext F (I → F)
local notation "E" => Ext F (J → F)

variable {check : Check F J} {whereAt : ℕ → ℕ} {idx : ℕ}

open Deferred Wedge.Recover
variable {V₀ R₀ : Type} [Fintype V₀] [DecidableEq V₀] [DecidableEq R₀]
  {τ : I → R₀ → Prop} {Θ : V₀ → Tagged F I R₀} {j₀ : V₀}
  {S₀ : Set V₀} {J₀ : Finset R₀} {X : List I} {Y : List J} {Δ : Set I}

variable {T : Tagged F I R₀} {D₀ D₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {E₀ E₁ : Ext F (J → F) ≃ₗ[F] Ext F (J → F)}

variable [DecidableEq F] {σ : Session F J} {grades : ℕ → ℤ} {Δ₀ : Set J}

def Converts (a b : Check F I) (α : Structure I) (o : ℕ) :=
  ∀ ⦃r⦄, o ≤ r → r < o+α.nodes → ∀ ⦃L π p s t j v B⦄,
    L ⊆ α.zone → j ∈ L → a r L π p s t j v B → b r L π p s t j v B

theorem retape {a b : Check F I}
    (c : Taped a r o α π p s P₀ B) (e : Converts a b α o) :
    Taped b r o α π p s P₀ B := by
  induction c with
  | void => exact .void
  | pair d v a => exact .pair d v a
  | @merge o α β _ _ _ _ _ _ _ _ _ d x y =>
    unfold Converts at e
    rw [Structure.nodes] at e
    exact .merge (x (fun _ l h _ _ _ _ _ _ _ _ g =>
      e l (by omega) (Set.Subset.trans g Set.subset_union_left)))
      (y (fun _ l h _ _ _ _ _ _ _ _ g =>
        e (by omega) (by omega) (Set.Subset.trans g Set.subset_union_right))) d
  | @raise o α _ _ _ _ _ _ _ _ _ _ _ a h w g f u t l z ih =>
    unfold Converts at e
    rw [Structure.nodes] at e
    exact .raise (ih (fun _ l h => e l (by omega))) a h w g f u t l
      (e (by exact Nat.le_add_right _ _) (by omega) (Set.Subset.refl _) h z)
  | adjust _ t g y => exact .adjust (y e) t g

theorem StoredCard.convert {i₀ : I} {a b : Check F I}
    (c : StoredCard a o τ T L i₀ π p s α B)
    (e : Converts a b α o) :
    StoredCard b o τ T L i₀ π p s α B := by
  obtain ⟨t,P,U,A,v,h,f,x⟩ := c
  exact ⟨t,P,U,A,v,h,retape f e,x⟩

end NR53.Wedge.Spin.Crop
