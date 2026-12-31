import NR53.WideLabRedoGround
import NR53.WideLabPanelCut

/-! Perform the actual ordinary reversal of the children and retain the complete delayed operator at its own cut node. -/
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

open Replace.Adaptive
open scoped Classical
variable [DecidableEq F] {τ : Session F I} {o o' : ℕ} {Δ : Set I} {grades : ℕ → ℤ}

open Wedge.Recover
variable {V₀ R₀ : Type} [Fintype V₀] [DecidableEq V₀] [DecidableEq R₀]
  {signs : I → R₀ → Prop} {Θ : V₀ → Tagged F I R₀} {j₀ : V₀}
  {S₀ S₁ : Set V₀} {J₀ J₁ : Finset R₀}
  {Λ Λ' : Set I} {z z' : Ext F (I → F)}

set_option maxHeartbeats 1900000 in
theorem Booked.cut {idx : ℕ} (r₀ : Held α.zone p s a b B G)
    (o : ∀ i, s i % 2 = 1) (pos : 0 < l)
    (child : Taped (LocalRead τ grades Δ) r idx α π p s P A₀) (g : Legal p s A) (u : Allowed p s a v)
    (off : Confined (liftAt A a v h) α.zone)
    (f : Realizes (stretch p a 1) s (installed P p A a v) (stars F a α.zone))
    (event : ∀ ⦃J x y⦄, Θ j₀ J 0 0 x y → y ≠ 0 →
       send (installed P p A a v) p s a b B G 0 0 x y ∧
         ∃ X, Origin α.zone (footprint signs J) ((A₀.trans (liftAt A a v h)).trans B) x X)
    (req : Redo τ grades Δ (idx+α.nodes) α.zone (edge a b p b) (edge a b s b) l b
      ((A₀.trans (liftAt A a v h)).trans B)) :
    Booked τ grades Δ idx signs Θ {j₀} (.stretchBy l α) α.zone π s
      (stretch (edge a b p) b l) (edge a b s) (gap a b p) (gap a b s)
      (leaf F (stretch (edge a b p) b l) (edge a b s) b α.zone)
      (LinearEquiv.refl F D) ((A₀.trans (liftAt A a v h)).trans B) := by
  refine ⟨Panel.cut r₀ o pos child.built g u off f event,?_⟩
  intro J y t n
  obtain ⟨x,chose⟩ := t.single rfl
  obtain ⟨k,z⟩ := event chose n
  have t₀ := r₀.tracked o pos child.built g u off f k (fun _ => z)
  obtain ⟨_,_,e,hb,_,_⟩ := t₀.sample
  refine ⟨support_of_exposure e hb,x,y,tight_self e,t₀,?_⟩
  intro nz chosen C₀ pre init
  have old : Port α.zone (stretch p a 1) s a (installed P p A a v) := by
    refine Port.real r₀.initial f ?_
    rintro _ _ _ _ ⟨x,y,e,rfl,_⟩
    exact off.inside (Set.Subset.refl _) (child.built.good.located e)
  have now := r₀.port o old pos
  have new := Port.leaf (F:=F) r₀.current (edge_odd o a b) (stretch (edge a b p) b l)
  have y₀ := now.at_star k
  rcases k with ⟨_,_,⟨x,y,m,rfl,rfl⟩,rfl,rfl⟩
  have nn : y ≠ 0 := by
    intro h₀
    exact nz (show G (peak p A a v y) = 0 by rw [h₀,map_zero,map_zero])
  obtain ⟨Z₁,input⟩ := z
  have ch : Chose Δ α.zone A₀ x := by
    refine ⟨Z₁,input.nodup,fun i => (input.labels i).trans (chosen i),?_⟩
    exact (liftAt A a v h).injective (B.injective input.equation)
  obtain ⟨⟨Z₀,q,P',A₁,E,T,X,r,lab,bal,sh⟩,mr⟩ := inspect_local child o m nn ch init pre
  obtain ⟨Y,k,c,ok⟩ := r₀.select o (odd_twist Z₀ o) g u off r.step r.away e y₀ nz
  have sel := r.mask ch
  refine c.printed ok pos r.build (fun _ _ => rfl) r.step (.of_link r.link)
    r.pairs r.link.subset (by simpa only [zero_add] using r.price)
    (by simpa only [zero_add] using r.balance) ?_ pre
    ⟨lab,bal,sh,mr.twisted sel⟩ req sel new.span
  rw [r.onto]
  exact earlier_span o g u (show (0:ℤ)<1 by decide) child.built.good.sound installed_raw f

end NR53.Wedge.Spin.Deferred
