import FastLDMI.Arms.Wall

/-! # Failed later terminals imply the rank-one identity on this site -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms
open Portal Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u q : Finset V} {f g a b x y : V → K}
    {X A : Site V K} {L M P : List (Site V K)} {p : Portal V K}

def Later (h : V → V) (B : Matrix V V K) (A : Site V K) (e : V → K) (t : Finset V) :=
  ∀ u, Packet h A.zone u → ¬Disjoint u t → ¬KernelTest B u A.normal e

theorem March.keep (q : March h B s P t) (m : u ⊆ s)
    (n : ∀ H ∈ P, Disjoint H.zone u) : u ⊆ t := by
  induction q with
  | nil => exact m
  | cons _ e _ _ ih =>
    rw [e] at m
    exact ih (fun _ z => (mem_union.mp (m z)).resolve_left
      (disjoint_left.mp (n _ (.head _)).symm z)) (fun _ z => n _ (.tail _ z))

theorem Later.cut (l : Later h B A b u)
    (c : Clean h B A.zone) (q : March h B A.zone P s)
    (j : Packet h s t) (v : Twin B t x y) (d : ¬Disjoint t u) :
    ((start A.normal b).process h B P).det x y = 0 := by
  by_contra n
  obtain ⟨w,f,g,e⟩ := (q.connect c A.normal b j v).mpr n
  exact l _ ⟨union_subset (f.trans sdiff_subset) (j.sub.trans q.sub),
    g.join j.whole,j.nonempty.mono subset_union_right⟩
    (fun p => d (p.mono_left subset_union_right)) e

theorem March.clean_site (q : March h B s P t) (k : Clean h B s)
    (x : X ∈ P) : Clean h B X.zone :=
  k.restrict (q.member x).2.1 (q.member x).1.whole

theorem Gap.wall (j : Gap h B A P X)
    (k : Clean h B A.zone) (a : A.Active h B)
    (q : March h B A.zone P (X.zone ∪ u)) (x : X.Active h B)
    (l : Later h B A b u) :
    Wall ((start A.normal b).process h B P) [X] := by
  rcases j with n|⟨D,M,s,t,v,f,g,rfl,w,c,d,e,y,z⟩
  · exact Wall.small _ (k.restrict (subset_union_left.trans q.sub) x.whole) x n
  have r : t ⊆ (s ∪ t) ∪ v := subset_union_right.trans subset_union_left
  have y₁ : t ⊆ u := by
    have y₂ : t ⊆ X.zone ∪ u := by
      apply q.keep (r.trans w.sub)
      intro H m
      rcases List.mem_append.mp m with n|n
      · exact (w.member n).2.2.mono_right r
      exact e.disjoint.mono_left (y _ (List.mem_append_left _ n)).1
    intro i n
    exact (mem_union.mp (y₂ n)).resolve_left (fun p => disjoint_left.mp e.disjoint
      ((y _ (by simp)).1 p) n)
  obtain ⟨t',m,f₀⟩ := w.incoming_hit k a r d z b
  rw [process_join]
  refine Wall.later (wall_of_ratio c (echo B t' g) (fun _ n => (y _ n).2) f₀ ?_)
    (fun H n => q.clean_site k (List.mem_append_right D n))
  intro s' p
  have i : Packet h ((s ∪ t) ∪ v) (s' ∪ t') :=
    ⟨(union_subset_union p.sub m.sub).trans subset_union_left,p.whole.join m.whole,
      m.nonempty.mono subset_union_right⟩
  refine l.cut k w i ((e.restrict p.sub m.sub).twin (p.broken c) (m.broken d)) ?_
  obtain ⟨j,n⟩ := m.nonempty
  exact not_disjoint_iff.mpr ⟨j,mem_union_right _ n,y₁ (m.sub n)⟩

end FastLDMI.Arms
