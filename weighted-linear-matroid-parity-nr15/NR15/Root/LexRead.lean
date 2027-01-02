import NR15.Root.LexStages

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

def Prevails (K : Matrix I I F) (h : I → I) (ρ ι : I → ℕ)
    (f : I → F) (A : Block I F) :=
  ∀ g H v, Flagged (test f g) A H v →
    ∀ X, Path.Choice h id X → Higher h ρ ι v.2 X → Hit K X f g → X = v.2

theorem prevails_empty (K : Matrix I I F) (h : I → I) (ρ ι : I → ℕ) (f : I → F) :
    Prevails K h ρ ι f [] := by
  rintro _ _ _ ⟨⟨_,e⟩,_⟩
  simp at e

theorem Before.hits {X Y : Finset I} (o : StarOrder h ι) (p : Before ι S T)
    (w : Higher h ρ ι Y X) (a : X ⊆ S ∪ T) (b : (Y ∩ T).Nonempty) :
    (X ∩ T).Nonempty := by
  obtain ⟨i,v⟩ := b
  obtain ⟨n,m⟩ := mem_inter.mp v
  have q (j) (z : j ∈ X) (u : ι i ≤ ι j) : (X ∩ T).Nonempty :=
    ⟨j,mem_inter.mpr ⟨z,(mem_union.mp (a z)).resolve_left
      (fun l => (p _ l _ m).not_ge u)⟩⟩
  rcases w i n with t|⟨j,t,r|r⟩
  · exact q _ t le_rfl
  · exact q _ t ((o _ _).mpr r.1).le
  exact q _ t r.2.le

theorem Prevails.next (v : Readout K h ρ f U B) (v' : Prevails K h ρ ι f B)
    (a : Front K h ρ S (T ∪ U) Rₚ Uₚ L)
    (b : Post K h ρ T U R A W) (d : S ∪ T ∪ U = univ)
    (q : ∀ g, Denied K h f g U → Ready K h T R Rₚ f g)
    (o : StarOrder h ι) (p : Before ι S T)
    (c : Strong h ρ ι Rₚ TestPath Uₚ)
    (z : Rule K h ρ ι R A) :
    Prevails K h ρ ι f (B ++ zip fold Uₚ A) := by
  intro g H y m X t w n
  rcases split_flag m with l|⟨P,_,l,r⟩
  · exact v' _ _ _ l X t w n
  have u := v.skip _ l
  obtain ⟨e,_,_⟩ := a.win b (q g u) r
  have s := u.subset d t n
  have l := (blend_tail I F).strong a.lane.order b.send.term c z.term o p
    (fun _ _ l => (a.lane.legal _ _ l).1) (fun _ _ l => (b.send.legal _ _ l).1)
  exact l _ (testing f g) _ _ r X w ((a.target b (q g u) X).mp
    ⟨⟨s,t,p.hits o w s e.2.2⟩,n⟩)

theorem Contour.prevails (s : Stars K h) (a : Contour K h ρ ι T V)
    (b : Front K h ρ S T Rₚ Uₚ L)
    (c : S ∪ T = univ) (e : Saturated K h f)
    (o : StarOrder h ι) (p : Before ι S T)
    (x : Strong h ρ ι Rₚ TestPath Uₚ) :
    Prevails K h ρ ι f (windows K V Uₚ) := by
  induction a generalizing S Rₚ Uₚ L with
  | finish => exact prevails_empty _ _ _ _ _
  | @step T l R A D m v r n u z y a ih =>
    have d := v.post s m u r
    rw [← union_assoc] at c
    have p' : Before ι S l.axes := fun _ t _ g => p _ t _ (mem_union_left _ g)
    refine Prevails.next ?_ ?_ b d c (fun _ t => v.ready s m u r a.placement.closed n b e t)
      o p' x z
    · by_cases k : l.axes = univ
      · have t : T = ∅ := eq_empty_iff_forall_notMem.mpr fun i m =>
          disjoint_left.mp u (k.symm ▸ mem_univ _) m
        rw [a.placement.empty t,t]
        exact read_zero ..
      exact a.placement.readout s (b.add s d k u) c e
    by_cases k : l.axes = univ
    · have t : T = ∅ := eq_empty_iff_forall_notMem.mpr fun i m =>
        disjoint_left.mp u (k.symm ▸ mem_univ _) m
      rw [a.placement.empty t]
      exact prevails_empty _ _ _ _ _
    refine ih (b.add s d k u) c ?_ ((blend_path I F).strong b.lane.order d.send.pass x
      (z.pass d.send) o p' (fun _ _ t => (b.lane.legal _ _ t).1)
      (fun _ _ t => (d.send.live t).1))
    intro i g j w
    exact (mem_union.mp g).elim (fun t => p _ t _ (mem_union_right _ w)) (fun t => y _ t _ w)

end NR15.Root.Flag
