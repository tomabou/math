import NR53.WideLabEveryProgram
import NR53.WideLabTagsTrace

/-! D.3. Compare testing the same raw aggregate through the exposed dictionary and through the actual hidden responses. -/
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

def footprint (τ : I → R₀ → Prop) (J : Finset R₀) := {i | ∃ e ∈ J, τ i e}

theorem footprint_union (τ : I → R₀ → Prop) (J J' : Finset R₀) :
    footprint τ (J ∪ J') = footprint τ J ∪ footprint τ J' := by
  ext k
  simp only [footprint,Set.mem_ofPred_eq,mem_union,Set.mem_union]
  grind

theorem Every.commutes (e : Every Θ S₀ J₀ x) (z : D) : z*x = x*z := by
  induction e with
  | empty => simp
  | more _ _ g _ h => rw [← mul_assoc,g,mul_assoc,h,mul_assoc]

structure Panel (τ : I → R₀ → Prop) (Θ : V₀ → Tagged F I R₀) (S₀ : Set V₀)
    (α : Structure I) (Ω : Set I) (π σ p s : I → ℤ) (γ ξ : ℤ)
    (Q : FamilyOut F I) (A₀ A₁ : Op) : Prop where
  valid : ValidAt α.zone Q p s
  physical : Spin A₀
  confined : Confined A₀ α.zone
  sound : ∀ ⦃J₀ y⦄, Every Θ S₀ J₀ y → y ≠ 0 → OnAxes α.zone y ∧
    ∃ x z, Exposure p s 0 0 (A₀ y) z ∧ Tracked α Ω π σ p s γ ξ Q A₁ (footprint τ J₀) x z

/-! Real components contribute no selection in this restoration pass. Reassigning the complementary labels preserves the response. -/
theorem Panel.ground (b : Built r α π p s Q A₀) (o : ∀ i, s i % 2 = 1) :
    Panel τ Θ ∅ α ∅ π s p s 0 0 Q A₀ A₀ := by
  refine ⟨b.good,b.operator,b.confined,?_⟩
  intro J y a _
  obtain ⟨rfl,rfl⟩ := a.zero
  rw [b.confined.one,show footprint τ ∅ = ∅ by ext;simp [footprint]]
  exact ⟨.unit,1,1,.nil,tracked_base b o⟩

theorem Panel.adjust (t₀ : Panel τ Θ S₀ α Ω π σ p s γ ξ Q A₀ A₁)
    (o : ∀ i, σ i % 2 = 1) (u : ∀ i, s i % 2 = 1)
    (v : ∀ i ∈ α.zone, π i = π' i ∧ σ i = σ' i ∧ p i = p' i ∧ s i = s' i) :
    Panel τ Θ S₀ α Ω π' σ' p' s' γ ξ Q A₀ A₁ := by
  refine ⟨t₀.valid.reassign (fun i h => (v i h).2.2),t₀.physical,t₀.confined,?_⟩
  intro J y a n
  obtain ⟨m,x,z,e,g⟩ := t₀.sound a n
  exact ⟨m,x,z,reset_outside e (t₀.confined.inside (Set.Subset.refl _) m)
    (fun i h => (v i h).2.2.1) (fun i h => (v i h).2.2.2),g.adjust o u v⟩

/-! Disjoint joins combine both the response that was tested and the true incoming pair words. -/
theorem Panel.join (a₀ : Panel τ Θ S₀ α Ω π σ p s γ ξ Q A₀ A₁)
    (b₀ : Panel τ Θ S₁ β Ω' π σ p s γ' ξ' Q' C₀ C₁) (d : Disjoint S₀ S₁)
    (m : Disjoint α.zone β.zone) (o : ∀ i, σ i % 2 = 1) (o₀ : ∀ i, s i % 2 = 1) :
    Panel τ Θ (S₀ ∪ S₁) (.merge α β) (Ω ∪ Ω') π σ p s (γ+γ') (ξ+ξ')
      (combine Q Q') (A₀.trans C₀) (A₁.trans C₁) := by
  refine ⟨a₀.valid.both b₀.valid,a₀.physical.chain b₀.physical,
    a₀.confined.join b₀.confined,?_⟩
  intro J y g n
  obtain ⟨J₀,J₁,y₀,y₁,c,h,rfl,rfl⟩ := g.split rfl d
  obtain ⟨e,x,z,w,u⟩ := a₀.sound c (left_ne_zero_of_mul n)
  obtain ⟨f,x',z',w',v⟩ := b₀.sound h (right_ne_zero_of_mul n)
  have v₀ := (a₀.confined.inside (Set.Subset.refl _) e).more
    (show α.zone ⊆ β.zoneᶜ from fun _ i => Set.disjoint_left.mp m i)
  have v₁ := f.more (show β.zone ⊆ α.zoneᶜ from fun _ i => Set.disjoint_left.mp m.symm i)
  rw [footprint_union]
  refine ⟨(e.more Set.subset_union_left).product (f.more Set.subset_union_right),
    x*x',z*z',?_,u.join v a₀.valid m o o₀⟩
  rw [LinearEquiv.trans_apply,h.commutes,a₀.confined.remote.product v₁,
    ← h.commutes,b₀.confined.remote.product v₀]
  simpa only [zero_add] using w.product w'

/-! Price exposures for the tested and actual expressions lift through the same ancestor. Their tight components agree. -/
theorem Panel.high (a₀ : Panel τ Θ S₀ α Ω π σ p s γ ξ Q A₀ A₁)
    (o : ∀ i, σ i % 2 = 1) (o₀ : ∀ i, s i % 2 = 1)
    (pos : 0 < l) (held : a ∈ α.zone)
    (g : Legal p s A) (u : Allowed p s a v)
    (off : Confined (liftAt A a v h) α.zone)
    (f : Realizes (stretch p a l) s (installed Q p A a v) (stars F a α.zone)) :
    Panel τ Θ S₀ (.stretchBy l α) Ω π σ (stretch p a l) s γ ξ
      (installed Q p A a v) (A₀.trans (liftAt A a v h)) (A₁.trans (liftAt A a v h)) := by
  refine ⟨⟨⟨f.empty,f.bound,rfl⟩,?_⟩,a₀.physical.chain (lift_spin _ _ _ _),
    a₀.confined.thenOp off,?_⟩
  · rintro _ _ _ _ ⟨x,y,e,rfl,_⟩
    exact off.inside (Set.Subset.refl _) (a₀.valid.located e)
  intro J y t n
  obtain ⟨e,x,z,w,b⟩ := a₀.sound t n
  exact ⟨e,_,_,lifted g u w o₀ (by decide) pos,b.high a₀.valid o o₀ pos held g u off f⟩

end NR53.Wedge.Spin.Deferred
