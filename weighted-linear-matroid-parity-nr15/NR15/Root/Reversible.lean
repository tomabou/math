import NR15.Root.FromResolution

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


open DNS.Spine DNS
theorem Ready.exit (s : Stars K h) (p : Front K h ρ Q (S ∪ T) Rₚ Uₚ L)
    (sf : Saturated K h f) (m : Disjoint S T)
    (u : AllOrNone h S) (v : AllOrNone h T)
    (e : End S c x) (b : Filled K h S c) (l : Later K (slice S c) T)
    (w : Exit K S T) (z : Denied K h f g T) :
    Ready K h S (ren (frame x) (Realizes K h S c)) Rₚ f g := by
  obtain ⟨d,r,t⟩ := exit_row e l w s.form m
  have h₀ : T ≠ univ := by
    obtain ⟨_,_,j,y,_⟩ := w
    exact fun n => disjoint_left.mp m y (n.symm ▸ mem_univ _)
  have o := (mouth s v t).openAt s p sf r subset_union_right h₀
    (fun _ q => ((mem_sdiff.mp q).2 (mem_sdiff.mp q).1).elim)
  exact p.ready s ((bridge s p r u v subset_union_left subset_union_right z o).weaken
    fun y i g t => b _ t _ i) e

theorem Ready.single (s : Stars K h) (u : UnitStar h i S) (e : End S c (axis F i)) :
    Ready K h S (ren (frame (axis F i)) (Realizes K h S c)) Rₚ f g := by
  refine fun _ _ _ => full_last s e ?_
  intro X v
  have t := inter_eq_left.mpr v.1
  obtain ⟨j,m,n,p⟩ := u.subset v.2.1 (by rw [t]; exact v.2.2)
  rw [t] at p
  rw [p]
  exact ⟨card_pair n.symm,on_axis (mem_insert_self ..)⟩

def Useful (K : Matrix I I F) (h : I → I) (T : Finset I) : Section I F → Prop
  | .first S i _ => Exit K S T ∨ UnitStar h i S
  | .second .. => True

def Bundle (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) :
    Section I F → Real I (Gate I F) → Cards I (Gate I F) → Prop
  | .first S i c, R, A => ∃ E, Normal K h S c ρ E ∧
      R = ren (frame (axis F i)) (Realizes K h S c) ∧ A = E.map (rename (frame (axis F i)))
  | .second S i, R, A => ∃ a, Arms h ρ S i a ∧
      R = Flag.all (a.map (rowArm F i)) ∧ A = a.map (rowArm F i)

variable {l : Section I F}

theorem Bundle.post (s : Stars K h) (t : l.Cert K h) (m : Bundle K h ρ l R A)
    (v : Disjoint l.axes T) (o : Later K l.W T) :
    Post K h ρ l.axes T R A l.W := by
  cases l with
  | first S i c =>
    obtain ⟨E,w,rfl,rfl⟩ := m
    exact w.full s t.2.2 t.2.1 ⟨i,t.atPin⟩ t.1 v o
  | second S i =>
    obtain ⟨a,w,rfl,rfl⟩ := m
    exact w.post s v (fun _ n => by simpa using o _ (Set.mem_singleton _) _ n)

theorem Bundle.ready (s : Stars K h) (t : l.Cert K h) (m : Bundle K h ρ l R A)
    (v : Disjoint l.axes T) (o : Later K l.W T) (u : AllOrNone h T) (e : Useful K h T l)
    (p : Front K h ρ Q (l.axes ∪ T) Rₚ Uₚ L)
    (sf : Saturated K h f) (z : Denied K h f g T) :
    Ready K h l.axes R Rₚ f g := by
  cases l with
  | first S i c =>
    obtain ⟨E,w,rfl,rfl⟩ := m
    rcases e with e|e
    · exact Ready.exit s p sf v t.1 u t.2.1 t.2.2 o e z
    exact Ready.single s e t.2.1
  | second S i =>
    obtain ⟨a,w,rfl,rfl⟩ := m
    exact fun _ _ _ => w.last s

end NR15.Root.Flag
