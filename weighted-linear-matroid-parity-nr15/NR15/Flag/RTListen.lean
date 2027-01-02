import NR15.Flag.RTCropped
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Crop.Back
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
variable {π' p' s' q' t' : J → ℤ} {f : J → F} {A' : Form F (J → F)}
  {c : ℕ} {P₂ : FamilyOut F J}


open NR15.Flag.RT
variable {R : I → I → Prop} {R' : J → J → Prop} {S : Set I} {S' : Set J}

set_option maxHeartbeats 800000 in
theorem Clip.listened (d : Clip e κ φ c)
    (a₀ : ∀ i j, R' i j → R (e i) (e j)) (c₀ : ∀ i, i ∈ S' ↔ e i ∈ S)
    (z₀ : Kept (Listening R S κ.Known) r o α π p s P₀ B) (u : α.zone ⊆ Set.range e)
    (odd : ∀ i, s i % 2 = 1) (bc : o = c+m) (r₁ : m+α.nodes ≤ φ.count) :
    ∃ α' Q₀ G, Frame e α α' ∧
      Kept (Listening R' S' φ.Known) r m α' (π ∘ e) (p ∘ e) (s ∘ e) Q₀ G ∧
      Projects e P₀ Q₀ ∧ Tracks e B G := by
  induction z₀ generalizing m with
  | void => exact ⟨_,_,_,.void,.void,Crop.base e,fun _ => rfl⟩
  | @pair o i j π p s n a b =>
    obtain ⟨k,rfl⟩ := u (show i ∈ (Structure.pair j i).zone from .inr rfl)
    obtain ⟨l,rfl⟩ := u (show j ∈ (Structure.pair j (e k)).zone from .inl rfl)
    refine ⟨_,_,_,.pair l k,.pair (fun v => n (congrArg e v)) ?_
      (fun _ => b _),duo e _ _ _ _,fun _ => rfl⟩
    rintro _ (rfl|rfl)
    · exact a _ (.inl rfl)
    exact a _ (.inr rfl)
  | @merge o α β _ _ _ _ _ _ _ _ _ y f g =>
    rw [Structure.nodes] at r₁
    obtain ⟨a,_,_,v,h,q,t⟩ := f (fun _ x => u (.inl x)) odd bc (by omega)
    obtain ⟨b,_,_,w,k,m,l⟩ := g (fun _ x => u (.inr x)) odd (m:=m+α.nodes) (by omega) (by omega)
    rw [← v.nodes] at k
    exact ⟨_,_,_,.merge v w,.merge h k (v.apart w y),q.both m,t.chain l⟩
  | @raise o α π p s P₀ B l a v h A _ pos held allow law off cross small bound all entry ih =>
    rw [Structure.nodes] at r₁
    have ed := bc
    obtain ⟨j,rfl⟩ := u held
    obtain ⟨γ,Q,G,y,k,b,t⟩ := ih u odd bc (by omega)
    rw [stretch_at]
    have z := travel e A j v h
    have g : Allowed (p ∘ e) (s ∘ e) j (v ∘ e) := fun _ m => allow _ m
    refine ⟨_,_,_,.raise l y,
      .raise k pos (y.mem.mpr held) g (legal e law) (y.off off) (y.blank cross)
        (fun _ n => small _ (y.mem.not.mp n)) (fun r _ q => bound r _ q) ?_
        ⟨d.known y entry.1 ed (by omega) _,by
          rw [← stretch_at]
          exact cropped_audible entry.2 (t.chain z) y u a₀ c₀⟩,b.next p A j v,t.chain z⟩
    intro m w
    rw [← y.zone]
    exact b.raise u odd law allow k.clean.built.good.sound w (all m w)
  | adjust _ o f g =>
    obtain ⟨α',Q,G,y,k,b,t⟩ := g u o bc r₁
    exact ⟨_,_,_,y,.adjust k (fun _ => o _) (fun i q => f _ (y.mem.mp q)),b,t⟩

end NR53.Wedge.Spin.Crop.Back
