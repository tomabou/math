import NR15.Tier.OAHands
/-! A partial ordered flag need only deal with solutions which
use its first piece. A probe missed by this prefix is independent
of all those solutions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

def Earliest (g : I → F) (A : Sequence I F) (v : Note I F) :=
  ∃ B C, A = B ++ v :: C ∧ Lost g B ∧ g ⬝ᵥ v.1 ≠ 0

def Best (K : Matrix I I F) (h : I → I) (S : Finset I) (f : I → F)
    (ρ ι : I → ℕ) (g : I → F) (X : Finset I) :=
  Won (Realizes K h S f) g X ∧
    ∀ Y, Higher h ρ ι X Y → Won (Realizes K h S f) g Y → Y = X

structure Front (K : Matrix I I F) (h : I → I) (S T : Finset I) (f : I → F)
    (ρ ι : I → ℕ) (A : Sequence I F) : Prop where
  miss : ∀ g, Lost g A → ∀ X, Won (Realizes K h (S ∪ T) f) g X → X ⊆ T
  first : ∀ g v, Earliest g A v → Best K h (S ∪ T) f ρ ι g v.2

theorem weak_to_higher (w : Weak h ρ X Y) : Higher h ρ ι X Y := by
  intro i m
  rcases w i m with u|⟨j,t,g,v⟩
  · exact .inl u
  exact .inr ⟨_,t,.inl ⟨g.symm,v⟩⟩

theorem earliest (q : Highest h ρ ι (Realizes K h S f) A) (e : Earliest g A v) :
    Best K h S f ρ ι g v.2 := by
  obtain ⟨_,_,t,u,z⟩ := e
  exact ⟨q.ordered.found _ _ _ t _ u z,q.forward _ _ _ t _ u z⟩

theorem Earliest.split (a : Earliest g (A ++ B) v) :
    Earliest g A v ∨ Lost g A ∧ Earliest g B v := by
  obtain ⟨P,D,e,l,q⟩ := a
  rcases List.append_eq_append_iff.mp e with ⟨L,y,m⟩|⟨L,y,m⟩
  · subst P
    exact .inr ⟨fun _ k => l _ (List.mem_append_left _ k),
      _,_,m,fun _ k => l _ (List.mem_append_right _ k),q⟩
  cases L with
  | nil =>
    rw [List.append_nil] at y
    subst P
    exact .inr ⟨l,[],D,m.symm,by simp [Lost],q⟩
  | cons w L =>
    simp only [List.cons_append,List.cons.injEq] at m
    exact .inl ⟨P,L,by rw [m.1]; exact y,l,q⟩

theorem lift_win (w : Won (Realizes K h T f) g X) (u : T ⊆ S) :
    Won (Realizes K h S f) g X := by
  obtain ⟨x,⟨m,e⟩,d⟩ := w
  exact ⟨x,⟨⟨m.1.trans u,m.2⟩,e⟩,d⟩

theorem drop_win (w : Won (Realizes K h S f) g X) (u : X ⊆ T) :
    Won (Realizes K h T f) g X := by
  obtain ⟨x,⟨m,e⟩,d⟩ := w
  exact ⟨x,⟨⟨u,m.2⟩,e⟩,d⟩

theorem compose (a : Front K h S T f ρ ι A)
    (r : Highest h ρ ι (Realizes K h T f) B) :
    Highest h ρ ι (Realizes K h (S ∪ T) f) (A ++ B) := by
  have y (g v) (e : Earliest g (A ++ B) v) : Best K h (S ∪ T) f ρ ι g v.2 := by
    rcases e.split with q|⟨l,z⟩
    · exact a.first g v q
    have b := earliest r z
    exact ⟨lift_win b.1 subset_union_right,fun X u m =>
      b.2 X u (drop_win m (a.miss g l X m))⟩
  exact ⟨r.order,⟨fun g l X m =>
    r.ordered.skip _ (fun _ k => l _ (List.mem_append_right _ k)) X
      (drop_win m (a.miss _ (fun _ k => l _ (List.mem_append_left _ k)) _ m)),
    fun _ _ _ e _ z j => (y _ _ ⟨_,_,e,z,j⟩).1,
    fun _ _ _ e _ z j X q => (y _ _ ⟨_,_,e,z,j⟩).2 X (weak_to_higher q)⟩,
    fun _ _ _ e _ z j => (y _ _ ⟨_,_,e,z,j⟩).2⟩

end NR15.Tier.OA
