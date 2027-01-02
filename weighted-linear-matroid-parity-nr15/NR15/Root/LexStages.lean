import NR15.Root.LexRebase

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


variable {ρ ι κ : I → ℕ}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}
  {L M D : List (Gate I F)}
  {A B : Cards I (Gate I F)} {R R' : Real I (Gate I F)}
  {Uₚ Vₚ : Cards I (PathList I F)} {Rₚ Dₚ : Real I (PathList I F)}
  {W : Set (I → F)} {V : Stages I F} {l : Section I F}
open DNS.Spine DNS

def FirstClass (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (l : Section I F)
    (R : Real I (Gate I F)) (A : Block I F) :=
  Bundle K h ρ l R A ∧ ∃ ι, StarOrder h ι ∧ Rule K h ρ ι R A

theorem FirstClass.full {E : Sequence I F} (a : LexNormal K h S c ρ E) (i : I) :
    FirstClass K h ρ (.first S i c) (ren (frame (axis F i)) (Realizes K h S c))
      (E.map (rename (frame (axis F i)))) := by
  obtain ⟨ι,b⟩ := a
  exact ⟨⟨E,b.ordered,rfl,rfl⟩,ι,b.order,.point b _⟩

theorem FirstClass.unit {u : List I} (b : Arms h ρ S i u) :
    FirstClass K h ρ (.second S i) (Flag.all (u.map (rowArm F i))) (u.map (rowArm F i)) := by
  obtain ⟨ι,t⟩ := initialOrder h
  have y := b.daily (K:=K)
  have m {X Y : Finset I} (a : X ⊆ S) (d : Y ⊆ S) :
      ∀ k ∈ X, ∀ l ∈ Y, h k = h l :=
    fun _ k _ l => ((b.star.2 _).mp (a k)).trans ((b.star.2 _).mp (d l)).symm
  refine ⟨⟨u,b,rfl,rfl⟩,ι,t,.basic y.term t
    (fun _ _ a _ _ d => m (y.legal _ _ a).1 (y.legal _ _ d).1),.basic y.via t ?_⟩
  rintro _ _ ⟨_,a,_⟩ _ _ ⟨_,d,_⟩
  exact m (y.legal _ _ a).1 (y.legal _ _ d).1

inductive Contour (K : Matrix I I F) (h : I → I) (ρ ι : I → ℕ) :
    Finset I → Stages I F → Prop where
  | finish : Contour K h ρ ι ∅ []
  | step {T : Finset I} {l : Section I F} {R : Real I (Gate I F)}
      {A : Block I F} {D : Stages I F}
      (cert : l.Cert K h)
      (bundle : Bundle K h ρ l R A)
      (later : Later K l.W T)
      (free : Useful K h T l)
      (apart : Disjoint l.axes T)
      (rule : Rule K h ρ ι R A)
      (before : Before ι l.axes T)
      (rest : Contour K h ρ ι T D) :
      Contour K h ρ ι (l.axes ∪ T) (A::D)

theorem Contour.placement (a : Contour K h ρ ι T V) : Placement K h ρ T V := by
  induction a with
  | finish => exact .finish
  | step c m l f d _ _ _ ih => exact .step c m l f d ih

theorem Contour.move (s : Stars K h) (a : Contour K h ρ ι T V)
    (b : Aligned T ι κ) : Contour K h ρ κ T V := by
  induction a with
  | finish => exact .finish
  | step c m l f d r p _ ih =>
    exact .step c m l f d (r.move (m.post s c d l).send (b.mono subset_union_left))
      (fun _ z _ y => (b _ (mem_union_left _ z) _ (mem_union_right _ y)).mp (p _ z _ y))
      (ih (b.mono subset_union_right))

def Suite (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (T : Finset I) (V : Stages I F) :=
  ∃ ι, StarOrder h ι ∧ Contour K h ρ ι T V

theorem Suite.placement (a : Suite K h ρ T V) : Placement K h ρ T V :=
  let ⟨_,_,q⟩ := a
  q.placement

theorem Suite.empty (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) :
    Suite K h ρ ∅ [] :=
  let ⟨_,t⟩ := initialOrder h
  ⟨_,t,.finish⟩

theorem Suite.prepend (s : Stars K h) (a : Suite K h ρ T V)
    (c : l.Cert K h) (m : FirstClass K h ρ l R A)
    (g : Later K l.W T) (q : Useful K h T l) (d : Disjoint l.axes T) :
    Suite K h ρ (l.axes ∪ T) (A::V) := by
  obtain ⟨b,ι,o,w⟩ := m
  obtain ⟨κ,r,v⟩ := a
  obtain ⟨j,t,f,u,u'⟩ := mergeOrder o r c.closed d
  exact ⟨j,t,.step c b g q d (w.move (b.post s c d g).send u) f (v.move s u')⟩

end NR15.Root.Flag
