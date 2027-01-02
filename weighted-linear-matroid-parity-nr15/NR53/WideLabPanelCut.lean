import NR53.WideLabPanelGround

/-! Restore a socket carrying a recorded physical word. Its raw factor in the upper input is the identity leaf response. -/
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

theorem tight_self (e : Exposure p s w d x y) : Exposure p s w d y y := by
  induction e with
  | nil => exact .nil
  | zero | up => exact .zero
  | add _ _ a b => exact a.add b
  | scale c _ a => exact a.scale c
  | left i _ a => exact a.left i

set_option maxHeartbeats 1200000 in
theorem Panel.cut (r₀ : Held α.zone p s a b B G)
    (o : ∀ i, s i % 2 = 1) (pos : 0 < l)
    (child : Built r α π p s P A₀) (g : Legal p s A) (u : Allowed p s a v)
    (off : Confined (liftAt A a v h) α.zone)
    (f : Realizes (stretch p a 1) s (installed P p A a v) (stars F a α.zone))
    (event : ∀ ⦃J x y⦄, Θ j₀ J 0 0 x y → y ≠ 0 →
       send (installed P p A a v) p s a b B G 0 0 x y ∧
         ∃ X, Origin α.zone (footprint τ J) ((A₀.trans (liftAt A a v h)).trans B) x X) :
    Panel τ Θ {j₀} (.stretchBy l α) α.zone π s
      (stretch (edge a b p) b l) (edge a b s) (gap a b p) (gap a b s)
      (leaf F (stretch (edge a b p) b l) (edge a b s) b α.zone)
      (LinearEquiv.refl F D) ((A₀.trans (liftAt A a v h)).trans B) := by
  refine ⟨(r₀.unfold_branch o pos child g u off f).valid,fun x => ⟨x,fun _ => rfl⟩,
    confined_id _ _,?_⟩
  intro J y t n
  obtain ⟨x,m⟩ := t.single rfl
  obtain ⟨k,z⟩ := event m n
  have h := r₀.tracked o pos child g u off f k (fun _ => z)
  obtain ⟨_,_,e,b,_,_⟩ := h.sample
  exact ⟨support_of_exposure e b,x,y,tight_self e,h⟩

end NR53.Wedge.Spin.Deferred
