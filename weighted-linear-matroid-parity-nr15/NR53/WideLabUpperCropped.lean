import NR53.WideLabUpperStored
import NR53.CropWalk

/-! The visible shape and its supports are transported together. -/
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

inductive UpperFrame (e : J ↪ I) : Upper I → Upper J → Prop
  | real {α : Structure I} {β : Structure J} (h : Frame e α β) :
      UpperFrame e (.real α) (.real β)
  | cut {α : Structure I} {β : Structure J} (l : ℤ) (h : Frame e α β) :
      UpperFrame e (.cut l α) (.cut l β)
  | merge {c d : Upper I} {u v : Upper J} (a : UpperFrame e c u) (b : UpperFrame e d v) :
      UpperFrame e (.merge c d) (.merge u v)
  | rise {c : Upper I} {u : Upper J} (l : ℤ) (a : UpperFrame e c u) :
      UpperFrame e (.rise l c) (.rise l u)

theorem UpperFrame.full (g : UpperFrame e c c') : Frame e c.full c'.full := by
  induction g with
  | real h => exact h
  | cut l h => exact .raise l h
  | merge _ _ a b => exact .merge a b
  | rise l _ h => exact .raise l h

theorem UpperFrame.nodes (g : UpperFrame e c c') : c'.nodes = c.nodes := by
  induction g with
  | real h => exact h.nodes
  | cut => rfl
  | merge _ _ a b => exact congrArg₂ Nat.add a b
  | rise l _ h => exact congrArg Nat.succ h

theorem shape_exists {e : J ↪ I} {α : Structure I} (u : α.zone ⊆ Set.range e) :
    ∃ α' : Structure J, Frame e α α' := by
  induction α with
  | void => exact ⟨_,.void⟩
  | pair j i =>
    obtain ⟨k,rfl⟩ := u (show i ∈ (Structure.pair j i).zone from .inr rfl)
    obtain ⟨l,rfl⟩ := u (show j ∈ (Structure.pair j (e k)).zone from .inl rfl)
    exact ⟨_,.pair l k⟩
  | merge _ _ a b =>
    obtain ⟨_,f⟩ := a (fun _ h => u (.inl h))
    obtain ⟨_,g⟩ := b (fun _ h => u (.inr h))
    exact ⟨_,.merge f g⟩
  | stretchBy l _ a =>
    obtain ⟨_,g⟩ := a u
    exact ⟨_,.raise l g⟩

theorem leaf_projects (h : Frame e α α') (u : α.zone ⊆ Set.range e) (p s : I → ℤ) (j : J) :
    Projects e (leaf F p s (e j) α.zone)
      (leaf F (p ∘ e) (s ∘ e) j α'.zone) := by
  intro w x
  constructor
  · rintro ⟨_,_,r|⟨k,m,n,rfl,rfl,rfl,rfl⟩⟩
    · obtain ⟨rfl,rfl,rfl,rfl⟩ := r
      exact ⟨1,⟨_,_,.inl ⟨rfl,rfl,rfl,rfl⟩⟩,map_one _⟩
    obtain ⟨i,rfl⟩ := u m
    refine ⟨_,⟨_,_,.inr ⟨i,h.mem.mpr m,fun v => n (congrArg e v),rfl,rfl,rfl,rfl⟩⟩,?_⟩
    rw [map_mul,into,into]
  · rintro ⟨_,⟨_,_,r|⟨k,m,n,rfl,rfl,rfl,rfl⟩⟩,rfl⟩
    · obtain ⟨rfl,rfl,rfl,rfl⟩ := r
      exact ⟨_,_,.inl ⟨rfl,rfl,map_one _,rfl⟩⟩
    rw [map_mul,into,into]
    exact ⟨_,_,.inr ⟨e k,h.mem.mp m,fun v => n (e.injective v),rfl,rfl,rfl,rfl⟩⟩

/-! Restrict the mixed forest along a reordering that preserves all leaves. -/
theorem Slots.upperKnown (q : Slots e κ φ) (g : UpperFrame e c c')
    (t : κ.Known (o+c.nodes) c.zone π p s l (e j) v B) (G : E ≃ₗ[F] E) :
    φ.Known (o+c'.nodes) c'.zone (π ∘ e) (p ∘ e) (s ∘ e) l j (v ∘ e) G := by
  rw [g.nodes]
  refine ⟨t.valid.trans_eq q.length.symm,fun i => ?_,(q.time _ t.valid).trans t.time,
    (q.price _ t.valid).trans t.base,q.pin _ t.valid _ t.pin,?_⟩
  · rw [q.zone _ t.valid,t.area]
    exact g.full.mem.symm
  funext i
  rw [q.row _ t.valid,t.row]
  rfl

set_option maxHeartbeats 1100000 in
theorem upper_restrict (d : Slots e κ φ)
    (m₀ : Upper.Kept κ.Known r o c ρ π p s P₀ B) (u : c.zone ⊆ Set.range e)
    (odd : ∀ i, s i % 2 = 1)
    (name : ∀ i, e i ∈ c.hidden → e (ν i) = ρ (e i)) :
    ∃ c' Q₀ G, UpperFrame e c c' ∧
      Upper.Kept φ.Known r o c' ν (π ∘ e) (p ∘ e) (s ∘ e) Q₀ G ∧
      Projects e P₀ Q₀ ∧ Tracks e B G := by
  induction m₀ with
  | real t =>
    obtain ⟨_,_,_,a,b,c,y⟩ := restrict_forest d t u odd
    exact ⟨_,_,_,.real a,.real b,c,y⟩
  | @cut o α ρ π p s l j pos pin id q b =>
    obtain ⟨k,rfl⟩ := u pin
    obtain ⟨α',g⟩ := shape_exists (α:=α) u
    exact ⟨_,_,_,.cut l g,.cut pos (g.mem.mpr pin)
      (fun i r => e.injective ((name i (g.mem.mp r)).trans (id _ (g.mem.mp r))))
      (fun i r => q _ (g.mem.mp r)) (fun _ => b _),leaf_projects g u p s k,fun _ => rfl⟩
  | @merge o α β _ _ _ _ _ _ _ _ _ _ y f g =>
    obtain ⟨a,_,_,v,h,q,t⟩ := f (fun _ x => u (.inl x)) odd (fun i h => name i (.inl h))
    obtain ⟨b,_,_,w,k,m,l⟩ := g (fun _ x => u (.inr x)) odd (fun i h => name i (.inr h))
    rw [← v.nodes] at k
    exact ⟨_,_,_,.merge v w,.merge h k (v.full.apart w.full y),q.both m,t.chain l⟩
  | @raise o α ρ π p s P₀ B l a v h A _ pos held allow law off cross small bound all entry ih =>
    obtain ⟨j,rfl⟩ := u held
    obtain ⟨γ,Q,G,y,k,b,t⟩ := ih u odd name
    rw [stretch_at]
    have z := travel e A j v h
    have g : Allowed (p ∘ e) (s ∘ e) j (v ∘ e) := fun _ m => allow _ m
    refine ⟨_,_,_,.rise l y,
      .raise k pos (y.full.mem.mpr held) g (legal e law) (y.full.off off) (y.full.blank cross)
        (fun _ n => small _ (y.full.mem.not.mp n)) (fun r _ q => bound r _ q) ?_
        (d.upperKnown y entry _),b.next p A j v,t.chain z⟩
    intro m w
    rw [Upper.zone,← y.full.zone]
    exact b.raise u odd law allow k.taped.built.good.sound w (all m w)
  | @adjust o α ρ ρ' π p s π' q t P₀ B _ priorOdd f g =>
    obtain ⟨α',Q,G,y,k,b,t⟩ := g u priorOdd (fun i r => (name i r).trans (f _ (α.hidden_subset r)).2.2.2.symm)
    exact ⟨_,_,_,y,.adjust k (fun _ => priorOdd _) (fun i q => by
      obtain ⟨h,k,l,_⟩ := f _ (y.full.mem.mp q)
      exact ⟨h,k,l,rfl⟩),b,t⟩

/-! Restriction preserves parity and the live row in each cut. -/
theorem Frame.fee (w : Frame e α α') (g : α.EvenFees π) : α'.EvenFees (π ∘ e) := by
  induction w with
  | void => trivial
  | pair => exact g
  | merge _ _ a b => exact ⟨a g.1,b g.2⟩
  | raise _ _ a => exact a g

theorem UpperFrame.fits (w : UpperFrame e c c') (g : c.FitsLeaves π s)
    (u : c.zone ⊆ Set.range e) : c'.FitsLeaves (π ∘ e) (s ∘ e) := by
  induction w with
  | real d => exact d.fee g
  | @cut α α' l d =>
    obtain ⟨⟨i,h,t⟩,q,k⟩ := g
    obtain ⟨j,rfl⟩ := u h
    refine ⟨⟨j,d.mem.mpr h,t⟩,fun a r b z => q _ (d.mem.mp r) _ (d.mem.mp z),?_⟩
    intro i r
    obtain ⟨a,v,m⟩ := k _ (d.mem.mp r)
    obtain ⟨b,rfl⟩ := u v
    exact ⟨b,d.mem.mpr v,fun t => m (congrArg e t)⟩
  | merge _ _ a b =>
    exact ⟨a g.1 (fun _ h => u (.inl h)),b g.2 (fun _ h => u (.inr h))⟩
  | rise _ _ a => exact a g u

theorem UpperFrame.uniform (w : UpperFrame e c c') (g : c.uniform s) :
    c'.uniform (s ∘ e) := by
  induction w with
  | real d => exact d.uniform g
  | cut => trivial
  | merge _ _ a b => exact ⟨a g.1,b g.2⟩
  | rise _ _ a => exact a g

end NR53.Wedge.Spin.Crop
