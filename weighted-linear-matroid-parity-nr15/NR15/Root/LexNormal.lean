import NR15.Root.LexRead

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

theorem Suite.normal (s : Stars K h) (a : Suite K h ρ univ V)
    (e : Saturated K h f) :
    LexNormal K h univ f ρ ((tables K V).map (rename (deliver f))) := by
  obtain ⟨ι,o,u⟩ := a
  have d := u.prevails s (Front.initial K h ρ) (empty_union _) e o
    (by simp [Before]) (Endure.single h ρ ι TestPath (skip I F)).strong
  refine ⟨ι,o,u.placement.normal s e,?_⟩
  intro H v D y g l q X t w
  obtain ⟨L,v',z,_,rfl⟩ := flag_map
    (show Flagged (fun x => g ⬝ᵥ x ≠ 0) _ H v from
      ⟨⟨D,y⟩,fun _ h b => b (l _ h),q⟩)
  have j : (fun x => g ⬝ᵥ x ≠ 0) ∘ deliver f = test f g := by
    ext i; simp [test,delivered]
  rw [j] at z
  exact d _ _ _ z _ w.hit.1.2.1 t w.hit.2

theorem Arms.highest {u : List I} (s : Stars K h) (m : Arms h ρ S i u) (f : I → F) :
    LexNormal K h S f ρ (u.map (spark f i)) := by
  obtain ⟨ι,o⟩ := initialOrder h
  have c : Ordered _ _ _ _ := m.normal s f
  refine ⟨ι,o,c,?_⟩
  intro H v D y g l q X t w
  obtain ⟨p,v',_⟩ := c.found _ _ _ y _ l q
  apply c.forward _ _ _ y _ l q X _ w
  intro j z
  rcases t j z with e|⟨k,a,b|b⟩
  · exact .inl e
  · exact .inr ⟨k,a,b.1.symm,b.2⟩
  exact (b.2.ne ((o _ _).mpr (((m.star.2 _).mp (v'.1.1 z)).trans
    ((m.star.2 _).mp (w.hit.1.1 a)).symm))).elim

theorem OrderedParts.suite {L : List (Section I F)} {n : ℕ}
    (s : Stars K h) (a : OrderedParts K h n T L ∅)
    (m : ∀ l ∈ L, Small n h l → l.Cert K h →
      ∃ R A, FirstClass K h ρ l R A) :
    ∃ V, Suite K h ρ T V := by
  induction L generalizing T with
  | nil =>
    cases a
    exact ⟨[],.empty ..⟩
  | cons b L ih =>
    cases a with
    | cons v t y z k a =>
      obtain ⟨R,A,e⟩ := m _ List.mem_cons_self y v
      obtain ⟨V,w⟩ := ih a (fun _ p => m _ (.tail _ p))
      have u := w.prepend s v e k z disjoint_sdiff
      rw [union_sdiff_of_subset t] at u
      exact ⟨_,u⟩

end NR15.Root.Flag
