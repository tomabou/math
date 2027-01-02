import NR15.Root.Reversible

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

open DNS.Spine DNS
variable {X Y Z : Finset I} {W : Set (I → F)}
  {L M : List (Section I F)} {l : Section I F}

theorem peel_hit (s : Stars K h) (u : Barrier K h S W)
    (i : W ⊆ Space K h T c) (b : Later K W (T \ S))
    (m : Live h T X) (z : Hit K X c g) (l : On (T \ S) g) :
    Live h (T \ S) X := by
  refine ⟨?_,m.2⟩
  intro j y
  refine mem_sdiff.mpr ⟨m.1 y,fun q => ?_⟩
  obtain ⟨x,v,t,n⟩ := u.meets _ m.2.1 ⟨j,mem_inter.mpr ⟨y,q⟩⟩
  refine n (z x ⟨t.1.mono inter_subset_left,?_⟩ (Space.orth s (i v))
    (zero_disjoint l (u.axis _ v) sdiff_disjoint))
  intro k e
  by_cases w : k ∈ S
  · exact t.2 _ (mem_inter.mpr ⟨e,w⟩)
  exact b x v _ (mem_sdiff.mpr ⟨m.1 e,w⟩)

theorem peel_space (s : Stars K h) (u : Barrier K h S W)
    (i : W ⊆ Space K h T c) (b : Later K W (T \ S))
    (y : x ∈ Space K h T c) (p : On (T \ S) x) :
    x ∈ Space K h (T \ S) c := by
  intro g v
  let w := extend (T \ S) (cut (T \ S) g)
  have eq (y : I → F) (q : On (T \ S) y) : g ⬝ᵥ y = w ⬝ᵥ y := by
    unfold w; rw [dot_cut q,dot_cut q,cut_extend]
  rw [eq x p]
  apply y
  intro X m h
  have l := peel_hit s u i b m h (extend_on _ _)
  exact v X l (fun z t a k => h z t a ((eq z (t.1.mono l.1)).symm.trans k))

theorem Reached.peel (s : Stars K h) (a : Reached K h X c T L U)
    (u : T ⊆ S \ Y) (v : Barrier K h Y W)
    (i : W ⊆ Space K h S c) (b : Later K W (S \ Y)) (e : S = X) :
    Reached K h (S \ Y) c T L U := by
  subst X
  induction a with
  | stop S z => exact .stop _ z
  | head t y n w a ih =>
    refine .head t y ?_ w (ih (sdiff_subset.trans u))
    exact fun _ m => peel_space s v i b (n m) (((t.barrier s).axis _ m).mono (y.trans u))

theorem on_space (s : Stars K h) (m : l.Cert K h)
    (k : l.W ⊆ Space K h T c) :
    ∃ i ∈ l.axes, ∃ X, Live h T X ∧ Hit K X c (axis F i) := by
  obtain ⟨j,p,w⟩ := s.arms l.pin
  let Q : Finset I := {h l.pin,j}
  have n : h l.pin ∈ Q ∩ l.axes := mem_inter.mpr
    ⟨mem_insert_self ..,m.closed _ m.atPin _ (s.idem _)⟩
  obtain ⟨x,d,_,t⟩ := (m.barrier s).meets Q (Path.one_choice (s.idem _) p w) ⟨_,n⟩
  obtain ⟨i,y⟩ := Function.ne_iff.mp t
  refine ⟨i,by_contra (fun e => y ((m.barrier s).axis _ d _ e)),?_⟩
  by_contra! b
  exact y ((axis_dot x i).symm.trans (k d _ b))

end NR15.Root.Flag
