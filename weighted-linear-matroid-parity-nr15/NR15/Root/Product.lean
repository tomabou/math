import NR15.Root.Combine

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


variable {α β γ : Type} {ρ : I → ℕ}
  {P : Tests α} {R : Real I α} {A L : Cards I α}
  {P' : Tests β} {R' : Real I β} {B M : Cards I β}
  {Y : Tests γ} {op : α → β → γ}
  {p : γ → Prop} {v : Item I α} {w : Item I β} {u : Item I γ}


structure Blend (op : α → β → γ) (P : Tests α) (P' : Tests β) (Y : Tests γ) : Prop where
  onR : ∀ p, Y p → ∀ y, P (applyR op p y)
  onL : ∀ p, Y p → ∀ x, P' (applyL op p x)

namespace Blend
variable (j : Blend op P P' Y) (c : Client h ρ R P A) (t : Dealer h ρ R' P' B)
  (s : Split h R R')
include j c

theorem loss (q : Y p) (m : Fail p (zip op A M)) {a : α} (r : R S a) :
    Fail (applyL op p a) M := fun w n b =>
  c.failed _ (j.onR p q _) (zip_lost m w n) _ ⟨a,r,b⟩

theorem promote (q : Y p) (b : ∃ D, B = M ++ w :: D)
    (m : Fail p (zip op A M)) (y : Flagged (applyR op p w.1) A L v) :
    ∃ a, R v.2 a ∧ Flagged (applyL op p a) B M w := by
  obtain ⟨a,r,l⟩ := c.found _ (j.onR p q _) _ _ y
  exact ⟨a,r,b,j.loss c q m r,l⟩

include t s
theorem client : Client h ρ (pairs op R R') Y (zip op A B) := by
  constructor
  · rintro p q m S ⟨_,⟨X,Z,x,y,z,d,_,rfl⟩,n⟩
    exact t.failed _ (j.onL _ q _) (j.loss c q m z) _ ⟨y,d,n⟩
  · intro p q H u a
    obtain ⟨L,v,M,w,b,m,y,rfl⟩ := ends a
    obtain ⟨x,l,n⟩ := j.promote c q b m y
    obtain ⟨z,d,e⟩ := t.found _ (j.onL _ q _) _ _ n
    exact ⟨op x z,⟨_,_,_,_,l,d,rfl,rfl⟩,e⟩
  intro p q H u a S f g
  obtain ⟨L,v,M,w,b,m,y,rfl⟩ := ends a
  obtain ⟨x,l,n⟩ := j.promote c q b m y
  obtain ⟨z,d,_⟩ := t.found _ (j.onL _ q _) _ _ n
  obtain ⟨_,⟨E,F,x',z',l',d',rfl,rfl⟩,e⟩ := g
  obtain ⟨k,o⟩ := s _ _ _ _ l d _ _ _ _ l' d' ρ f
  obtain ⟨u,v'⟩ := t.stable _ (j.onL _ q _) _ _ n _ (j.onL _ q _) (j.loss c q m l')
    F o ⟨z',d',e⟩
  rw [c.top _ (j.onR _ q _) _ _ y _ k ⟨x',l',v'⟩,u]
  rfl

end Blend

theorem first_signal {p : α → Prop} (b : ¬Fail p A) :
    ∃ H v, Flagged p A H v := by
  induction A with
  | nil => simp [Fail] at b
  | cons a A ih =>
    by_cases w : p a.1
    · exact ⟨[],a,⟨A,rfl⟩,by simp [Fail],w⟩
    obtain ⟨H,v,⟨D,rfl⟩,u,t⟩ := ih (fun e => b (by simpa [Fail,w] using e))
    exact ⟨a::H,v,⟨D,rfl⟩,by simpa [Fail,w] using u,t⟩

end NR15.Root.Flag
