import NR15.Root.ReverseOrder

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


def Space (K : Matrix I I F) (h : I → I) (S : Finset I) (c : I → F) :
    Set (I → F) :=
  {x | ∀ g, (∀ X, Live h S X → ¬Hit K X c g) → g ⬝ᵥ x = 0}

theorem visible_space (s : DNS.Spine.Stars K h)
    (t : OpenAt L f (Space K h T d)) :
    ∃ B, Live h T B ∧ ∃ y, Ray K B d y ∧ Seen L f y := by
  obtain ⟨x,m,u⟩ := t
  obtain ⟨a,b,n⟩ := u.source
  by_contra! z
  apply n
  apply m
  intro X y e
  obtain ⟨w,r,v⟩ := e.ray (flat_choice s y.2.1 y.2.2)
  exact z X y _ r (b _ v)

theorem Cross.sub {X Y : Finset I} (t : Cross K S T c d)
    (x : X ⊆ S) (y : Y ⊆ T) : Cross K X Y c d :=
  ⟨t.form,t.apart.mono x y,fun _ i _ j => t.entry _ (y i) _ (x j)⟩

theorem no_pair (s : DNS.Spine.Stars K h) (a : Front K h ρ Q U Rₚ Uₚ L)
    (r : Cross K S T c d) (b : DNS.AllOrNone h S) (k : DNS.AllOrNone h T)
    (u : S ⊆ U) (v : T ⊆ U) (z : Denied K h f g T)
    {X Y : Finset I} (l : Live h S X) (j : Live h T Y)
    (t : Ray K X c x) (e : Ray K Y d y) : Miss L f g x y := by
  apply (a.lane.missing a.test).mpr
  intro P M m
  by_contra q
  have p := (a.lane.legal _ _ m)
  have lc : Live h U (X ∪ Y) := ⟨union_subset (l.1.trans u) (j.1.trans v),
    choice_union b k l.1 j.1 r.apart l.2.1 j.2.1,l.2.2.mono subset_union_left⟩
  have test := ((r.sub l.1 j.1).hit (flat_choice s l.2.1 l.2.2)
    (flat_choice s j.2.1 j.2.2) (f:=(visit M f g).1) (g:=(visit M f g).2)).mpr
      ⟨x,y,t,e,q⟩
  have w := (a.lane.act _ p.1 p.2 _ lc f g).mpr ⟨M,m,test⟩
  refine z _ (choice_union a.lane.area a.closed p.1 lc.1 a.apart p.2 lc.2.1)
    (j.2.2.mono ?_) w
  exact fun _ i => mem_inter.mpr ⟨mem_union_right _ (mem_union_right _ i),j.1 i⟩

theorem bridge (s : DNS.Spine.Stars K h) (a : Front K h ρ Q U Rₚ Uₚ L)
    (r : Cross K S T c d) (b : DNS.AllOrNone h S) (k : DNS.AllOrNone h T)
    (u : S ⊆ U) (v : T ⊆ U) (z : Denied K h f g T)
    (t : OpenAt L f (Space K h T d)) : Blind L f g (Space K h S c) := by
  obtain ⟨Y,j,y,e,m⟩ := visible_space s t
  apply blind m
  intro x i M n
  let l := (visit M f g).1
  let w := (visit M f g).2
  have o : row l w y ⬝ᵥ x = 0 := by
    apply i
    intro X d q
    obtain ⟨x',p,t'⟩ := q.ray (flat_choice s d.2.1 d.2.2)
    apply t'
    rw [eval,flip,neg_eq_zero]
    exact no_pair s a r b k u v z d j p e M n
  exact (by rw [eval,flip,neg_eq_zero] at o; exact o)

end NR15.Root.Flag
