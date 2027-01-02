import NR15.Tier.SwCut
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}

variable {Z Z' : List (Fin n)} {init : Fin n → ℤ}

open Spin.Deferred
variable {h g : Fin n → F} {e : Ext F (Fin n → F)}
local notation "dt" => dotProductEquiv F (Fin n)

theorem apply_root (u : Spin A₀) (t : A₀ 1 = 1) :
    H₀.C (A₀ e) = push (mat A₀) ((forestForm H₀ A₀).C e) := by
  have a := factor (chain u (paired H₀)) (vac_ne (root_one t H₀)) e
  rw [root_one t,mul_one,root_mat u t] at a
  exact a

theorem test_common (u : Spin A₀) (t : A₀ 1 = 1)
    (w : Spin B₀) (b₁ : B₀ 1 = 1)
    (c : Pulls D (mat B₀) (mat A₀))
    (j : physical (forestForm H₀ A₀) = physical (forestForm F₀ B₀)) :
    tested H₀ h g (A₀ e) = tested F₀ (D *ᵥ h) (D *ᵥ g) (B₀ e) := by
  have y (v : Fin n → F) : (dt (D *ᵥ v)).comp (mat B₀) = (dt v).comp (mat A₀) := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,dotProductEquiv_apply_apply,
      dotProductEquiv_apply_apply,← c,dotProduct_mulVec,vecMul_transpose]
  rw [tested_eq,tested_eq,apply_root u t,apply_root w b₁,cut_push,cut_push,cut_push,
    cut_push,vac_push,vac_push,y,y,Contacts.physical_unique j]

end NR15.Radius
