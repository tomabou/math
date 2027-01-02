import NR15.Root.LastPair

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


variable {ρ : I → ℕ}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}

variable {L M D : List (Gate I F)}


variable {A B : Cards I (Gate I F)} {R R' : Real I (Gate I F)}
    {Uₚ Vₚ : Cards I (PathList I F)} {Rₚ Dₚ : Real I (PathList I F)}


def Final (h : I → I) (S T : Finset I) (X : Finset I) :=
  X ⊆ S ∪ T ∧ Path.Choice h id X ∧ (X ∩ T).Nonempty

def test (f g : I → F) (v : Gate I F) := det f g v.1 v.2 ≠ 0

theorem testing (f g : I → F) : TestRows (test f g) := ⟨_,_,fun _ => Iff.rfl⟩

theorem full_last (s : DNS.Spine.Stars K h) (u : End S c p)
    (e : ∀ X, Live h S X → X.card = 2 ∧ On X p) :
    Effective K h S (ren (frame p) (Realizes K h S c)) f g := by
  intro X
  have y (x : Live h S X) : Effective K h X (ren (frame p) (Realizes K h X c)) f g :=
    effective_pair s ⟨(e _ x).2,u.norm⟩ (e _ x).1
  constructor
  · rintro ⟨x,t⟩
    obtain ⟨_,⟨w,z,rfl⟩,n⟩ := (y x X).mp ⟨⟨Subset.refl _,x.2⟩,t⟩
    exact ⟨_,⟨w,⟨x,z.2⟩,rfl⟩,n⟩
  rintro ⟨_,⟨w,z,rfl⟩,n⟩
  exact ⟨z.1,((y z.1 X).mpr ⟨_,⟨w,⟨⟨Subset.refl _,z.1.2⟩,z.2⟩,rfl⟩,n⟩).2⟩

def Ready (K : Matrix I I F) (h : I → I) (T : Finset I) (R : Real I (Gate I F))
    (Rₚ : Real I (PathList I F)) (f g : I → F) :=
  ∀ X M, Rₚ X M → Effective K h T R (visit M f g).1 (visit M f g).2

variable {W : Set (I → F)}
theorem Front.target (a : Front K h ρ S (T ∪ U) Rₚ Uₚ L)
    (b : Post K h ρ T U R A W) (q : Ready K h T R Rₚ f g) (X : Finset I) :
    (Final h S T X ∧ Hit K X f g) ↔ Pass (pairs fold Rₚ R) (Flag.test f g) X := by
  have e := a.apart.mono_right (subset_union_left (s₁:=T) (s₂:=U))
  constructor
  · rintro ⟨⟨m,d,l⟩,w⟩
    have o : Live h T (X ∩ T) := ⟨inter_subset_right,restrict_choice b.closed d,l⟩
    rw [union_cut m,a.lane.act _ inter_subset_right (restrict_choice a.lane.area d)
      _ ⟨o.1.trans subset_union_left,o.2⟩] at w
    obtain ⟨M,v,y⟩ := w
    obtain ⟨u,z,n⟩ := (q _ _ v _).mp ⟨o,y⟩
    exact ⟨fold M u,⟨_,_,_,_,v,z,union_cut m,rfl⟩,
      by rw [Flag.test,fold_eq]; exact n⟩
  rintro ⟨_,⟨Y,Z,M,v,j,z,rfl,rfl⟩,p⟩
  rw [Flag.test,fold_eq] at p
  obtain ⟨m,y⟩ := a.lane.legal _ _ j
  obtain ⟨l,n⟩ := (q _ _ j _).mpr ⟨v,z,p⟩
  refine ⟨⟨union_subset_union m l.1,choice_union a.lane.area b.closed m l.1 e y l.2.1,?_⟩,?_⟩
  · rw [union_comm,inter_eq l.1 m e.symm]; exact l.2.2
  rw [a.lane.act _ m y _ ⟨l.1.trans subset_union_left,l.2⟩]
  exact ⟨M,j,n⟩

theorem Front.loss (a : Front K h ρ S (T ∪ U) Rₚ Uₚ L)
    (b : Post K h ρ T U R A W) (q : Ready K h T R Rₚ f g)
    (w : Fail (Flag.test f g) (zip fold Uₚ A)) :
    ∀ X, Final h S T X → ¬Hit K X f g :=
  fun X y z => (a.finalize b).failed _ (testing f g) w X
    ((a.target b q X).mp ⟨y,z⟩)

theorem Front.win (a : Front K h ρ S (T ∪ U) Rₚ Uₚ L)
    (b : Post K h ρ T U R A W) (q : Ready K h T R Rₚ f g)
    {v : Item I (Gate I F)} (w : Flagged (Flag.test f g) (zip fold Uₚ A) B v) :
    Final h S T v.2 ∧ Hit K v.2 f g ∧
    ∀ X, Final h S T X → Weak h ρ v.2 X → Hit K X f g → X = v.2 :=
  let t := a.finalize b
  let y := (a.target b q _).mpr (t.found _ (testing f g) _ _ w)
  ⟨y.1,y.2,fun _ z m h => t.top _ (testing f g) _ _ w _ m ((a.target b q _).mp ⟨z,h⟩)⟩

end NR15.Root.Flag
