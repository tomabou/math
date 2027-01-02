import NR15.Root.Boards
import NR15.Root.Highest

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


variable {ρ ι κ : I → ℕ} {α β γ : Type} {P : Tests α} {R : Real I α} {A L : Cards I α}
  {P' : Tests β} {R' : Real I β} {B M : Cards I β}
  {Y : Tests γ} {op : α → β → γ}
  {p : γ → Prop} {v : Item I α} {w : Item I β} {u : Item I γ}

def Strong (h : I → I) (ρ ι : I → ℕ) (R : Real I α) (P : Tests α) (A : Cards I α) :=
  ∀ p, P p → ∀ H v, Flagged p A H v →
    ∀ S, Higher h ρ ι v.2 S → Pass R p S → S = v.2

def Endure (h : I → I) (ρ ι : I → ℕ) (R : Real I α) (P : Tests α) (A : Cards I α) :=
  ∀ p, P p → ∀ H v, Flagged p A H v →
    ∀ q, P q → Fail q H → ∀ S, Higher h ρ ι v.2 S → Pass R q S → S = v.2 ∧ q v.1

theorem Endure.rename (e : Endure h ρ ι R P A) (f : α → β)
    (m : ∀ q, P' q → P (q ∘ f)) : Endure h ρ ι (ren f R) P' (A.map (rename f)) := by
  intro q t M w g a b z X y h₁
  obtain ⟨L,v,c,rfl,rfl⟩ := flag_map g
  obtain ⟨_,⟨x,h₂,rfl⟩,h₃⟩ := h₁
  exact e _ (m q t) _ _ c _ (m a b) (fail_map z) _ y ⟨x,h₂,h₃⟩

theorem Endure.append (a : Endure h ρ ι R P A) (c : Client h ρ R P A)
    {Z : Real I α} {D : Cards I α} (b : Endure h ρ ι Z P D)
    (m : ∀ S T x y, R S x → Z T y → ¬Higher h ρ ι S T) :
    Endure h ρ ι (plus R Z) P (A++D) := by
  intro p d H v e q f g X w y
  rcases split_flag e with l|⟨L,rfl,_,r⟩
  · obtain ⟨u,t,_⟩ := c.found _ d _ _ l
    obtain ⟨z,j|j,k⟩ := y
    · exact a _ d _ _ l _ f g _ w ⟨z,j,k⟩
    exact (m _ _ _ _ t j w).elim
  obtain ⟨z,j|j,k⟩ := y
  · exact (c.failed _ f (fail_app g).1 _ ⟨z,j,k⟩).elim
  exact b _ d _ _ r _ f (fail_app g).2 _ w ⟨z,j,k⟩

theorem Endure.single (h : I → I) (ρ ι : I → ℕ) (P : Tests α) (v : Item I α) :
    Endure h ρ ι (singleton v) P [v] := by
  rintro p d H z e _ _ _ _ _ ⟨_,⟨rfl,rfl⟩,q⟩
  rw [(flagged_single e).2.1]
  exact ⟨rfl,q⟩

theorem Endure.strong (a : Endure h ρ ι R P A) : Strong h ρ ι R P A :=
  fun p d _ _ g _ y t => (a _ d _ _ g _ d g.2.1 _ y t).1

theorem Endure.basic (e : Dealer h ρ R P A) (order : StarOrder h ι)
    (one : ∀ X a, R X a → ∀ Y b, R Y b → ∀ i ∈ X, ∀ j ∈ Y, h i = h j) :
    Endure h ρ ι R P A := by
  intro p d H v g q r w X y t
  obtain ⟨a,z,_⟩ := e.found _ d _ _ g
  obtain ⟨b,z',l⟩ := t
  refine e.stable _ d _ _ g _ r w _ ?_ ⟨b,z',l⟩
  intro i m
  rcases y i m with n|⟨j,n,u|u⟩
  · exact .inl n
  · exact .inr ⟨j,n,u.1.symm,u.2⟩
  exact (u.2.ne ((order _ _).mpr (one _ _ z _ _ z' i m j n))).elim

end NR15.Root.Flag
