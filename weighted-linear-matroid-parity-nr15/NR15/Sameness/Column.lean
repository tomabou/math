import NR15.Sameness.Bounds

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sameness

open NR53 NR53.Front Skew Skew.Hubs Wedge Spin Phys Reader Collect
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Ridge NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m w r e o t u : ℕ}
  {i j x y : Fin n} {a b root : Fin n → Fin n} {h : Fin n → Pile F}
  {p s π : Fin n → ℤ} {L S : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {T : Fin n → FamilyOut F (Fin n)}
  {b₀ b₁ b₂ b₃ κ : Replace.Packet F} {z : Roll.Layer F}
  {c : Deck F n} {f : ℕ → ℕ}
variable {χ : Fin n → Bool} {K C J G D : Matrix (Fin n) (Fin n) F}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {α β : Spin.Structure (Fin n)} {π' p' : Fin n → ℤ}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ H₁ : Form F (Fin n → F)}
  {X : Type} {τ : Reprice.Task X n}
open Phys.Reader.Collect.ByOwner
variable [NeZero n]
open Matrix NR15.Leaflet
variable {D' G' J' : Matrix (Fin n) (Fin n) F} {t₀ : ℤ} {χ' : Fin n → Bool}
  {c' : Deck F n} {κ' : Replace.Packet F}
open NR15.Radius
variable {R : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {g : Spin A₀} {g' : Spin A₁} {t₁ : ℤ} {Q : FamilyOut F (Fin n)}
variable {Z Y : List (Fin n)} {r₀ : Bool} {σ : Fin n → ℤ}
  {v w : Fin n → F} {E : Ext F (Fin n → F)}
  {A B : Type} {init : Fin n → ℤ}

namespace Join
variable (q : Join root χ c c' p p' K D G M N)
include q

theorem column (r : c.pin j = j)
    (u : (Pane.cut (part c.pin j) D *ᵥ axis F j) i ≠ 0) :
    p j ≤ clamp (part c.pin j) p' i := by
  have d : j ∈ part c.pin j := r
  rw [Matrix.mulVec,dot_axis] at u
  by_cases e : i ∈ part c.pin j
  · rw [Pane.at_row e] at u
    rw [clamp,ite_eq_left e]
    exact q.lift _ _ u
  rw [Pane.outside e,Matrix.one_apply,ite_eq_right (show i ≠ j from fun h => e (h.symm ▸ d))] at u
  exact (u rfl).elim

theorem lifted (r : c.pin x = j) (u : D⁻¹ x i ≠ 0) :
    let S := part c.pin j
    ∃ v, Pane.cut S D *ᵥ v = axis F i ∧ v x ≠ 0 ∧ clamp S p' i = p' i := by
  let S := part c.pin j
  have a : x ∈ S := r
  have b : i ∈ S := (internal_inverse q.loc _ _ u).symm.trans r
  obtain ⟨h,g⟩ := Pane.invert q.iso q.loc (q.part0 j)
  refine ⟨(Pane.cut S D)⁻¹ *ᵥ axis F i,?_,?_,ite_eq_left b⟩
  · rw [mulVec_mulVec,mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h),one_mulVec]
  rw [Matrix.mulVec,dot_axis,g,Pane.at_row a]
  exact u
end Join


end NR15.Sameness
