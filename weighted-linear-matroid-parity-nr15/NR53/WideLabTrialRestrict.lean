import NR53.WideLabLedgerDisplay
import NR53.WideLabTrialFinish

/-! A price trace restricts to retained axes and a contiguous postorder interval. -/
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

variable {check : Check F J} {whereAt : ℕ → ℕ} {idx : ℕ}

def LiftRead (e : J ↪ I) (whereAt : ℕ → ℕ) (check : Check F J)
    (o : ℕ) (L : Set I) (π p s : I → ℤ) (l : ℤ) (j : I) (v : I → F)
    (U : D ≃ₗ[F] D) :=
  ∀ k, e k = j → ∀ G, Tracks e U G → Confined G (e ⁻¹' L) →
    check (whereAt o) (e ⁻¹' L) (π ∘ e) (p ∘ e) (s ∘ e) l k (v ∘ e) G

set_option maxHeartbeats 1100000 in
theorem restrict_taped
    (c : Taped (LiftRead e whereAt check) r o α π p s P₀ B) (u : α.zone ⊆ Set.range e)
    (odd : ∀ i, s i % 2 = 1) (place : ∀ j < α.nodes, whereAt (o+j) = idx+j) :
    ∃ α' Q₀ G, Frame e α α' ∧
      Taped check r idx α' (π ∘ e) (p ∘ e) (s ∘ e) Q₀ G ∧
      Projects e P₀ Q₀ ∧ Tracks e B G := by
  induction c generalizing idx with
  | void => exact ⟨_,_,_,.void,.void,base e,fun _ => rfl⟩
  | @pair _ i j π p s n a b =>
    obtain ⟨k,rfl⟩ := u (show i ∈ (Structure.pair j i).zone from .inr rfl)
    obtain ⟨l,rfl⟩ := u (show j ∈ (Structure.pair j (e k)).zone from .inl rfl)
    refine ⟨_,_,_,.pair l k,.pair (fun v => n (congrArg e v)) ?_
      (fun _ => b _),duo e _ _ _ _,fun _ => rfl⟩
    rintro _ (rfl|rfl)
    · exact a _ (.inl rfl)
    exact a _ (.inr rfl)
  | @merge _ α β _ _ _ _ _ _ _ _ _ y f g =>
    rw [Structure.nodes] at place
    obtain ⟨a,_,_,v,h,q,t⟩ := f (fun _ x => u (.inl x)) odd (fun j h => place j (by omega))
    obtain ⟨b,_,_,w,k,m,l⟩ := g (idx:=idx+a.nodes) (fun _ x => u (.inr x)) odd
      (fun j t => by rw [v.nodes,Nat.add_assoc,Nat.add_assoc,place _ (by omega)])
    exact ⟨_,_,_,.merge v w,.merge h k (v.apart w y),q.both m,t.chain l⟩
  | @raise _ α π p s P₀ B l a v h A _ pos held allow law off small bound all req ih =>
    rw [Structure.nodes] at place
    obtain ⟨j,rfl⟩ := u held
    obtain ⟨γ,Q,G,y,k,b,t⟩ := ih u odd (fun j t => place j (by omega))
    rw [stretch_at]
    have z := travel e A j v h
    have g : Allowed (p ∘ e) (s ∘ e) j (v ∘ e) := fun _ m => allow _ m
    have w := y.mem.mpr held
    have m := fun i q => small _ (y.mem.not.mp (show i ∉ γ.zone from q))
    refine ⟨_,_,_,.raise l y,
      .raise k pos w g (legal e law) (y.off off) m (fun r _ q => bound r _ q) ?_ ?_,
        b.next p A j v,t.chain z⟩
    · intro m w
      rw [← y.zone]
      exact b.raise u odd law allow k.built.good.sound w (all m w)
    have f := req j rfl _ (t.chain z) (by
      rw [y.zone]
      exact k.built.confined.thenOp (isolated (h:=show (v ∘ e) j = 1 from h) w (y.off off) m))
    rw [place _ (by omega),y.zone,← y.nodes] at f
    exact f
  | adjust _ o f g =>
    obtain ⟨α',Q,G,y,k,b,t⟩ := g u o place
    exact ⟨_,_,_,y,.adjust k (fun _ => o _) (fun i q => f _ (y.mem.mp q)),b,t⟩

end NR53.Wedge.Spin.Crop
