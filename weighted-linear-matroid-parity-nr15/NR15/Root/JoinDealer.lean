import NR15.Root.LiftDealer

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


variable {Z : Real I α} {D : Cards I α}
def plus (R Z : Real I α) : Real I α := fun S x => R S x ∨ Z S x

theorem Dealer.append (a : Dealer h ρ R P A) (b : Dealer h ρ Z P D)
    (m : ∀ S T x y, R S x → Z T y → ¬Weak h ρ S T) :
    Dealer h ρ (plus R Z) P (A++D) := by
  apply dealer
  · rintro p d e X ⟨x,u|u,y⟩
    · exact a.failed _ d (fail_app e).1 X ⟨x,u,y⟩
    exact b.failed _ d (fail_app e).2 X ⟨x,u,y⟩
  · intro p d H v e
    rcases split_flag e with l|⟨L,_,_,r⟩
    · obtain ⟨u,t,n⟩ := a.found _ d _ _ l
      exact ⟨u,.inl t,n⟩
    obtain ⟨u,t,n⟩ := b.found _ d _ _ r
    exact ⟨u,.inr t,n⟩
  intro p d H v e q f g X w y
  rcases split_flag e with l|⟨L,rfl,_,r⟩
  · obtain ⟨u,t,_⟩ := a.found _ d _ _ l
    obtain ⟨z,j|j,k⟩ := y
    · exact a.stable _ d _ _ l _ f g _ w ⟨z,j,k⟩
    exact (m _ _ _ _ t j w).elim
  obtain ⟨z,j|j,k⟩ := y
  · exact (a.failed _ f (fail_app g).1 _ ⟨z,j,k⟩).elim
  exact b.stable _ d _ _ r _ f (fail_app g).2 _ w ⟨z,j,k⟩

theorem flagged_single {p : α → Prop} {z : Item I α}
    (w : Flagged p [v] A z) : A = [] ∧ z = v ∧ p z.1 := by
  obtain ⟨⟨D,t⟩,_,g⟩ := w
  cases A
  · simp at t
    exact ⟨rfl,t.1.symm,g⟩
  simp at t

def singleton (a : Item I α) : Real I α := fun X y => X = a.2 ∧ y = a.1

theorem single (h : I → I) (ρ : I → ℕ) (P : Tests α) (v : Item I α) :
    Dealer h ρ (singleton v) P [v] := by
  apply dealer
  · rintro _ _ a _ ⟨_,⟨_,rfl⟩,m⟩
    exact a _ List.mem_cons_self m
  · intro p d H z e
    obtain ⟨_,rfl,y⟩ := flagged_single e
    exact ⟨_,⟨rfl,rfl⟩,y⟩
  rintro p d H z e _ _ _ _ _ ⟨_,⟨rfl,rfl⟩,q⟩
  rw [(flagged_single e).2.1]
  exact ⟨rfl,q⟩

theorem client_empty (h : I → I) (ρ : I → ℕ) (P : Tests α) :
    Dealer h ρ (fun _ _ => False) P ([] : Cards I α) := by
  apply dealer
  · rintro _ _ _ _ ⟨_,h,_⟩; exact h
  · rintro _ _ _ _ ⟨⟨_,e⟩,_⟩; simp at e
  rintro _ _ _ _ ⟨⟨_,e⟩,_⟩; simp at e

def all (A : Cards I α) : Real I α := fun X y => (y,X) ∈ A

theorem sorted (h : I → I) (ρ : I → ℕ) (P : Tests α)
    (e : A.Pairwise (fun u v => ¬Weak h ρ u.2 v.2)) : Dealer h ρ (all A) P A := by
  induction A with
  | nil =>
    rw [show all ([] : Cards I α) = (fun _ _ => False) by ext; simp [all]]
    exact client_empty h ρ P
  | cons v A ih =>
    obtain ⟨m,g⟩ := List.pairwise_cons.mp e
    rw [show all (v::A) = plus (singleton v) (all A) by
      ext X y; cases v; simp [all,plus,singleton,and_comm]]
    exact (single _ _ _ v).append (ih g) (fun _ _ _ _ t y =>
      by rw [t.1]; exact m _ y)

end NR15.Root.Flag
