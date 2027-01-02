import NR53.WideLabUpperCropped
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
open NR53.Wedge.Spin.Deferred
variable {c d₀ : Upper I} {c' d₀' : Upper J} {ρ : I → I} {ν : J → J}

set_option maxHeartbeats 800000 in
theorem remap_forest 
    (c : Built r α π p s P₀ B) (u : α.zone ⊆ Set.range e)
    (odd : ∀ i, s i % 2 = 1) :
    ∃ α' Q₀ G, Frame e α α' ∧
      Built r α' (π ∘ e) (p ∘ e) (s ∘ e) Q₀ G ∧
      Projects e P₀ Q₀ ∧ Tracks e B G := by
  induction c with
  | void => exact ⟨_,_,_,.void,.void,base e,fun _ => rfl⟩
  | @pair i j π p s n a b =>
    obtain ⟨k,rfl⟩ := u (show i ∈ (Structure.pair j i).zone from .inr rfl)
    obtain ⟨l,rfl⟩ := u (show j ∈ (Structure.pair j (e k)).zone from .inl rfl)
    refine ⟨_,_,_,.pair l k,.pair (fun v => n (congrArg e v)) ?_
      (fun _ => b _),duo e _ _ _ _,fun _ => rfl⟩
    rintro _ (rfl|rfl)
    · exact a _ (.inl rfl)
    exact a _ (.inr rfl)
  | @merge α β _ _ _ _ _ _ _ _ _ y f g =>
    obtain ⟨a,_,_,v,h,q,t⟩ := f (fun _ x => u (.inl x)) odd
    obtain ⟨b,_,_,w,k,m,l⟩ := g (fun _ x => u (.inr x)) odd
    exact ⟨_,_,_,.merge v w,.merge h k (v.apart w y),q.both m,t.chain l⟩
  | @raise α π p s P₀ B l a v h A _ pos held allow law off small bound all ih =>
    obtain ⟨j,rfl⟩ := u held
    obtain ⟨γ,Q,G,y,k,b,t⟩ := ih u odd
    rw [stretch_at]
    have z := travel e A j v h
    have g : Allowed (p ∘ e) (s ∘ e) j (v ∘ e) := fun _ m => allow _ m
    refine ⟨_,_,_,.raise l y,
      .raise k pos (y.mem.mpr held) g (legal e law) (y.off off)
        (fun _ n => small _ (y.mem.not.mp n)) (fun r _ q => bound r _ q) ?_,b.next p A j v,t.chain z⟩
    intro m w
    rw [← y.zone]
    exact b.raise u odd law allow k.good.sound w (all m w)
  | adjust _ o f g =>
    obtain ⟨α',Q,G,y,k,b,t⟩ := g u o
    exact ⟨_,_,_,y,.adjust k (fun _ => o _) (fun i q => f _ (y.mem.mp q)),b,t⟩

set_option maxHeartbeats 1100000 in
theorem remap_upper 
    (m₀ : Upper.Build r c ρ π p s P₀ B) (u : c.zone ⊆ Set.range e)
    (odd : ∀ i, s i % 2 = 1)
    (name : ∀ i, e i ∈ c.hidden → e (ν i) = ρ (e i)) :
    ∃ c' Q₀ G, UpperFrame e c c' ∧
      Upper.Build r c' ν (π ∘ e) (p ∘ e) (s ∘ e) Q₀ G ∧
      Projects e P₀ Q₀ ∧ Tracks e B G := by
  induction m₀ with
  | real t =>
    obtain ⟨_,_,_,a,b,c,y⟩ := remap_forest t u odd
    exact ⟨_,_,_,.real a,.real b,c,y⟩
  | @cut α ρ π p s l j pos pin id q b =>
    obtain ⟨k,rfl⟩ := u pin
    obtain ⟨α',g⟩ := shape_exists (α:=α) u
    exact ⟨_,_,_,.cut l g,.cut pos (g.mem.mpr pin)
      (fun i r => e.injective ((name i (g.mem.mp r)).trans (id _ (g.mem.mp r))))
      (fun i r => q _ (g.mem.mp r)) (fun _ => b _),leaf_projects g u p s k,fun _ => rfl⟩
  | @merge α β _ _ _ _ _ _ _ _ _ _ y f g =>
    obtain ⟨a,_,_,v,h,q,t⟩ := f (fun _ x => u (.inl x)) odd (fun i h => name i (.inl h))
    obtain ⟨b,_,_,w,k,m,l⟩ := g (fun _ x => u (.inr x)) odd (fun i h => name i (.inr h))
    exact ⟨_,_,_,.merge v w,.merge h k (v.full.apart w.full y),q.both m,t.chain l⟩
  | @raise α ρ π p s P₀ B l a v h A _ pos held allow law off small bound all ih =>
    obtain ⟨j,rfl⟩ := u held
    obtain ⟨γ,Q,G,y,k,b,t⟩ := ih u odd name
    rw [stretch_at]
    have z := travel e A j v h
    have g : Allowed (p ∘ e) (s ∘ e) j (v ∘ e) := fun _ m => allow _ m
    refine ⟨_,_,_,.rise l y,
      .raise k pos (y.full.mem.mpr held) g (legal e law) (y.full.off off)
        (fun _ n => small _ (y.full.mem.not.mp n)) (fun r _ q => bound r _ q) ?_,b.next p A j v,t.chain z⟩
    intro m w
    rw [Upper.zone,← y.full.zone]
    exact b.raise u odd law allow k.good.sound w (all m w)
  | @adjust α ρ ρ' π p s π' q t P₀ B _ priorOdd f g =>
    obtain ⟨α',Q,G,y,k,b,t⟩ := g u priorOdd (fun i r => (name i r).trans (f _ (α.hidden_subset r)).2.2.2.symm)
    exact ⟨_,_,_,y,.adjust k (fun _ => priorOdd _) (fun i q => by
      obtain ⟨h,k,l,_⟩ := f _ (y.full.mem.mp q)
      exact ⟨h,k,l,rfl⟩),b,t⟩

end NR53.Wedge.Spin.Crop
