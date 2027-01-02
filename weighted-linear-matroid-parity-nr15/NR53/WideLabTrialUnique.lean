import NR53.WideLabLedgerDisplay

/-! The restriction of a tree and the restriction of a linear operator are unique. -/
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

theorem Frame.same (u : Frame e α α') (w : Frame e α β') : α' = β' := by
  induction u generalizing β' with
  | void => cases w; rfl
  | pair i j =>
    generalize h : Structure.pair (e i) (e j) = t at w
    cases w <;> simp [e.injective.eq_iff] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | merge _ _ x y =>
    cases w with
    | merge u v => rw [x u,y v]
  | raise l _ x =>
    cases w with
    | raise _ u => rw [x u]

theorem Tracks.same (u : Tracks e B G) (w : Tracks e B G') : G = G' := by
  ext z
  rw [← take_push e (G z),← take_push e (G' z),← u z,← w z]

end NR53.Wedge.Spin.Crop
