import NR53.WideLabCompleted
import NR53.WideLabPanelCut

/-! The graded replacement and the restored corner use the exact same recovery labels. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "Iso" => (I → F) ≃ₗ[F] (I → F)
variable {p s q t : I → ℤ} {L : Set I} {a b i j k : I}
  {w d l : ℤ} {x y : Ext F (I → F)}
  {B G C H : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {A Z : Form F (I → F)}
  {v : I → F} {P : FamilyOut F I}
variable {X Y : List I} {E T R U : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {h : v a = 1}
  {δ : I → F}

variable {α β : Structure I} {r : Bool} {π σ π' σ' p' s' u t' : I → ℤ}
  {J Ω Ω' : Set I} {γ ξ γ' ξ' : ℤ} {Z₀ Z₁ : List I}
  {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Q P' Q' : FamilyOut F I}
variable {Δ Δ' : Set I} {z z' : Ext F (I → F)} {K : Form F (I → F)}
open Wedge.Recover
variable {V₀ R₀ : Type} [Fintype V₀] [DecidableEq V₀] [DecidableEq R₀]
  {τ : I → R₀ → Prop} {Θ : V₀ → Tagged F I R₀} {j₀ : V₀}
  {S₀ S₁ : Set V₀} {J₀ J₁ : Finset R₀}

theorem Panel.complete (a₀ : Panel τ Θ S₀ α Ω π σ p s γ ξ Q A₀ A₁)
    (o : ∀ i, σ i % 2 = 1) (base : ∀ i ∉ α.zone, σ i = s i) (a : α.uniform σ)
    (leg : Legal p s A) (k : Every Θ S₀ J₀ y)
    (nonzero : vac ((forestForm A A₀).C y) ≠ 0) :
    ∃ x Z₀ q t P A₂ B E X K, Replacement α Ω π σ p s γ ξ Q A₁ x Z₀ q t P A₂ B E X ∧
      Restored α Ω π σ p γ ξ A A₁ Z₀ q K ∧
      ∀ i, i ∈ Z₀ ↔ i ∈ footprint τ J₀ := by
  have n : y ≠ 0 := fun e => nonzero (by rw [e,map_zero,map_zero])
  obtain ⟨_,x,z,v,r⟩ := a₀.sound k n
  have h : vac ((exactForm p A).C z) ≠ 0 := by
    unfold exactForm
    rw [(v.contract leg.zero_slack).scalar.2,ite_eq_left rfl,forestForm_vac A a₀.physical
      a₀.confined.one]
    exact nonzero
  have nz : z ≠ 0 := fun e => h (by rw [e,map_zero,map_zero])
  obtain ⟨Y,u⟩ := r.source nz
  obtain ⟨Z₀,q,t,P,A₂,B,E,X,c⟩ := r.recover nz
  unfold exactForm at h
  rw [(r.sample.2.2.1.contract leg.zero_slack).scalar.2,ite_eq_left rfl] at h
  obtain ⟨K,g⟩ := c.completed o base a leg h
  exact ⟨x,Z₀,q,t,P,A₂,B,E,X,K,c,g,c.identifies u⟩

end NR53.Wedge.Spin.Deferred
