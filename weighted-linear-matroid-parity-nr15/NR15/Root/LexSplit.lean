import NR15.Root.LexClient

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

def Before (ι : I → ℕ) (S T : Finset I) := ∀ i ∈ S, ∀ j ∈ T, ι i < ι j

theorem Before.split {X Y E G : Finset I} (o : StarOrder h ι) (t : Before ι S T)
    (a : X ⊆ S) (b : Y ⊆ T) (c : E ⊆ S) (d : G ⊆ T)
    (z : Higher h ρ ι (X ∪ Y) (E ∪ G)) :
    Higher h ρ ι Y G ∧ (G = Y → Higher h ρ ι X E) := by
  constructor
  · intro i m
    have f (j) (e : j ∈ E ∪ G) (l : ι i ≤ ι j) : j ∈ G :=
      (mem_union.mp e).resolve_left (fun w => (t j (c w) i (b m)).not_ge l)
    rcases z i (mem_union_right _ m) with n|⟨j,n,u|u⟩
    · exact .inl (f _ n le_rfl)
    · exact .inr ⟨j,f _ n ((o _ _).mpr u.1).le,.inl u⟩
    exact .inr ⟨j,f _ n u.2.le,.inr ⟨fun g => u.1 (mem_union_right _ g),u.2⟩⟩
  rintro rfl i m
  have f (j) (e : j ∈ E ∪ G) (l : ι j ≤ ι i) : j ∈ E :=
    (mem_union.mp e).resolve_right (fun w => (t i (a m) j (d w)).not_ge l)
  rcases z i (mem_union_left _ m) with n|⟨j,n,u|u⟩
  · exact .inl (f _ n le_rfl)
  · exact .inr ⟨j,f _ n ((o _ _).mpr u.1).ge,.inl u⟩
  refine .inr ⟨j,(mem_union.mp n).resolve_right ?_,.inr ⟨?_,u.2⟩⟩
  · exact fun g => u.1 (mem_union_right _ g)
  exact fun g => u.1 (mem_union_left _ g)

theorem Blend.strong (j : Blend op P P' Y) (c : Client h ρ R P A)
    (t : Dealer h ρ R' P' B) (g : Strong h ρ ι R P A) (u : Endure h ρ ι R' P' B)
    (o : StarOrder h ι) (d : Before ι S T) (a : ∀ X x, R X x → X ⊆ S)
    (b : ∀ X x, R' X x → X ⊆ T) :
    Strong h ρ ι (pairs op R R') Y (zip op A B) := by
  intro p q H u' w X f m'
  obtain ⟨L,v,M,w,k,m,y,rfl⟩ := ends w
  obtain ⟨x,l,n⟩ := j.promote c q k m y
  obtain ⟨z,q',_⟩ := t.found _ (j.onL _ q _) _ _ n
  obtain ⟨_,⟨E,F,x',z',l',d',rfl,rfl⟩,e⟩ := m'
  obtain ⟨r,r'⟩ := d.split o (a _ _ l) (b _ _ q') (a _ _ l') (b _ _ d') f
  obtain ⟨s,h'⟩ := u _ (j.onL _ q _) _ _ n _ (j.onL _ q _) (j.loss c q m l')
    F r ⟨z',d',e⟩
  rw [g _ (j.onR _ q _) _ _ y _ (r' s) ⟨x',l',h'⟩,s]
  rfl

end NR15.Root.Flag
