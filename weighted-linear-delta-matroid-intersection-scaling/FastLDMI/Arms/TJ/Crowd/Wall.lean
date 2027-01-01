import FastLDMI.Arms.TJ.Crowd.Parallel

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Crowd

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s t u v w D : Finset V} {g f x y r : V → K} {j k : V}
    {P M L R : List (Site V K)} {X Y : Site V K}
    {C : V → V → K} {l : List V}

open Portal


def Silent (h : V → V) (B : Matrix V V K) (s : Finset V)
    (l : List V) (C : V → V → K) (r : V → K) (u : Finset V) :=
  ∀ j ∈ l, Later h B (SiteOf s C j) r u

theorem Fork.wall (j' : Fork h B w l C P X)
    (k : Clean h B w) (a : Span h B w l C)
    (q : March h B w P (X.zone ∪ u)) (x : X.Active h B)
    (g' : Silent h B w l C r u) (n : j ∈ l) :
    Wall ((start (C j) r).process h B P) [X] := by
  rcases j' with d|⟨D,M,s,t,v,f,g,rfl,p,c,d,e,y,z⟩
  · exact Wall.small _ (k.restrict (subset_union_left.trans q.sub) x.whole) x d

  have link : t ⊆ (s ∪ t) ∪ v := subset_union_right.trans subset_union_left
  have y₁ : t ⊆ u := by
    have y₂ : t ⊆ X.zone ∪ u := by
      apply q.keep (link.trans p.sub)
      intro H m
      rcases List.mem_append.mp m with n|n
      · exact (p.member n).2.2.mono_right link
      exact e.disjoint.mono_left (y _ (List.mem_append_left _ n)).1
    intro i n
    exact (mem_union.mp (y₂ n)).resolve_left (fun p => disjoint_left.mp e.disjoint
      ((y _ (by simp)).1 p) n)

  obtain ⟨i,q',t',m,f₀⟩ := incoming_hit a p k d z r
  have det (j) (n : j ∈ l) (s') (v' : Packet h s s') :
      ((start (C j) r).process h B D).det (echo B s' f) (echo B t' g) = 0 := by
    have h' : Packet h ((s ∪ t) ∪ v) (s' ∪ t') :=
      ⟨(union_subset_union v'.sub m.sub).trans subset_union_left,v'.whole.join m.whole,
       m.nonempty.mono subset_union_right⟩
    refine (g' _ n).cut k p h' ((e.restrict v'.sub m.sub).twin
      (v'.broken c) (m.broken d)) ?_
    obtain ⟨j,n⟩ := m.nonempty
    exact not_disjoint_iff.mpr ⟨j,mem_union_right _ n,y₁ (m.sub n)⟩
  rw [process_join]
  exact Wall.later (parallel_wall (q:=(start (C i) r).process h B D) c (echo B t' g) (fun _ n => (y _ n).2)
    (linked (fun _ => Iff.rfl)) f₀ (det _ n) (det _ q'))
    (fun H n => q.clean_site k (List.mem_append_right D n))

end Crowd

end
end FastLDMI.Arms.TJ
