import NR53.WideLabVacuum

/-! Return the graded replacement together with the physical certificate. -/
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

theorem Replacement.completed (c : Replacement α Ω π σ p s γ ξ Q A₀ x Z₀ q t P A₁ B E X)
    (o : ∀ i, σ i % 2 = 1) (base : ∀ i ∉ α.zone, σ i = s i) (a : α.uniform σ)
    (leg : Legal p s A) (n : vac (A.C x) ≠ 0) :
    ∃ K, Restored α Ω π σ p γ ξ A A₀ Z₀ q K := by
  obtain ⟨K,m,e⟩ := c.commit o base a leg n
  have g : A₀ ((toggle F Z₀).symm 1) = x := by
    rw [c.link.equation,c.link.fresh.one,c.step.unit]
  exact ⟨K,⟨c.link.nodup,c.link.subset,c.pairs,c.hidden,c.price,c.balance,
    fun i h => (c.away i h).1,c.total,m,by rwa [g],fun z => by rw [g];exact e z⟩⟩

theorem Ready.complete (r : Ready α Ω π σ p s γ ξ Q A₀)
    (o : ∀ i, σ i % 2 = 1) (base : ∀ i ∉ α.zone, σ i = s i) (a : α.uniform σ)
    (leg : Legal p s A) :
    ∃ x Z₀ q t P A₁ B E X K, Replacement α Ω π σ p s γ ξ Q A₀ x Z₀ q t P A₁ B E X ∧
      Restored α Ω π σ p γ ξ A A₀ Z₀ q K := by
  obtain ⟨x,⟨Z₀,q,t,P,A₁,B,E,X,c⟩,u⟩ := r.vacuum leg
  obtain ⟨K,g⟩ := c.completed o base a leg u
  exact ⟨x,Z₀,q,t,P,A₁,B,E,X,K,c,g⟩

end NR53.Wedge.Spin.Deferred
