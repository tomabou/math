import NR15.Capture.Row

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Capture


open NR53 Matrix Finset Module Skew NR53.Branched
open NR53.Wedge NR53.Wedge.Spin
open scoped Classical symmDiff
variable {F : Type} [Field F] {r p n m : ℕ}
  {A : Mat F r p} {J V K : Selection p} {S T : Selection r}
  {a : Layout p S n} {b : Layout p T m}
  {D : Chart.Marks F}
  {u v : Ext F (Fin n → F) →ₗ[F] F}
  {x y : Ext F (Fin n → F)} {B : Wedge.Form F (Fin n → F)}
  {z w : Fin n → F} {i j : Fin n} {L : Set (Fin n)}
local notation "Vec" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F


theorem proportional (h : ∀ x, u x ≠ 0 ↔ v x ≠ 0) : ∃ c : F, ∀ x, v x = c * u x := by
  have k : ∀ x, u x = 0 → v x = 0 := fun x e => by
    by_contra w
    exact (h _).mpr w e
  by_cases b : ∃ y, u y ≠ 0
  · obtain ⟨y,r⟩ := b
    refine ⟨v y / u y,fun x => ?_⟩
    have e := k (x - (u x / u y) • y) (by rw [map_sub,map_smul,smul_eq_mul,
      div_mul_cancel₀ _ r,sub_self])
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at e
    rw [e];ring
  push Not at b
  exact ⟨0,fun x => (k x (b x)).trans (zero_mul _).symm⟩

theorem homogeneous {c : F} (q : Curve A J a u) (e : ∀ x, v x = c * u x) : Curve A J a v := by
  intro x l
  have u₁ : Chart.coeff J (input v x ∘ a.leg) (output v x ∘ a.leg) =
      c • Chart.coeff J (input u x ∘ a.leg) (output u x ∘ a.leg) := by
    funext i
    simp [Chart.coeff,input,output,e,mul_ite]
  have u₂ : Chart.units a (output v x) = c • Chart.units a (output u x) := by
    funext i
    simp [Chart.units,output,e]
  rw [u₁,u₂,Matrix.mulVec_smul,← smul_add,q x l,smul_zero]

theorem Curve.parallel (f : Curve A J a u) (e : ∀ x, u x ≠ 0 ↔ v x ≠ 0) : Curve A J a v := by
  obtain ⟨c,d⟩ := proportional e
  exact homogeneous f d

theorem Saved.parallel (f : Saved A J a u D) (e : ∀ x, u x ≠ 0 ↔ v x ≠ 0) : Saved A J a v D := by
  obtain ⟨U,x,y⟩ := f
  exact ⟨U,x,y.parallel e⟩


end NR15.Capture
