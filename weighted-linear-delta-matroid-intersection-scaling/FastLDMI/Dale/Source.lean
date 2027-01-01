import FastLDMI.Dale.Bridge

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Dale
open Global.Finder Arms Polar Gale Coast Shoal Crag Reef Ford Weir Arms.TJ
noncomputable section

variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {i j y : V} {g f : V → K} {v : V} {s t a b : Finset V}
    {A X Y : Site V K} {c N k : ℕ} {p : V}
    {C : Context U V K} {P R : List (Site V K)}
    {w₀ : Axis U} {d : Axis V} {r : List V} {q : V → V} {Q : V → ℤ}

variable {x : Input C f q p r Q k}
    {y₀ : Step C.hub C.form s f A t}
    {z : Trek C.hub C.form s f (A::P) b}


namespace Input
include x y₀ z

theorem connected : f A.pivot ≠ 0 ∨ Coast.Row C.form univ A := by
  obtain ⟨i,u,n⟩ := x.paired A.pivot (mem_univ _)
  have y : ¬A.off (Star.unitVec K i) := by
    intro y
    have e := y i (y₀.here.whole _ y₀.here.mem _ u)
    simp [n,n.symm] at e
  obtain ⟨a,j,w,m⟩ := y₀.here.power _ y
  by_cases g : ∃ j ∈ t, C.form A.pivot j ≠ 0
  · exact Or.inr (Coast.row y₀.split g (subset_univ _))
  push Not at g
  exact Or.inl (y₀.force (w₀:=z) (g:=Star.unitVec K i) (u:=a)
    ⟨⟨j,w,nonempty_of_test m⟩,m⟩ fun v => v.flip.nonzero g)

theorem admission : Admitted C.dummy C.mate A := by
  rcases x.connected (y₀:=y₀) (z:=z) with h|r
  · have j (i) (v : i ∈ A.zone) (e : i ∈ C.dummy) : A.normal i = 0 :=
      (mul_eq_zero.mp ((y₀.off i v).symm.trans (x.row i e))).resolve_left h
    exact ⟨fun _ m => j _ (mem_filter.mp m).1 (mem_filter.mp m).2.1,
      fun _ v e y => (y (j _ v e)).elim⟩
  obtain ⟨i,n,w⟩ := x.sparse.normal r (subset_univ _) x.calm.alt
  refine ⟨?_,fun _ h y p _ k e b => x.sparse.sparse.apart _ (mem_univ _) y _
    (mem_univ _) e ((w _ k e b).trans (w _ h y p).symm)⟩
  intro j k
  obtain ⟨a,d,b⟩ := mem_filter.mp k
  exact by_contra fun u => n (w _ a d u ▸ b)

theorem priced : TJ.Mono A.zone Q A.normal := by
  intro i h u j n v
  rcases x.connected (y₀:=y₀) (z:=z) with y|⟨k,b,_,m,g⟩
  · exact x.mono i (mem_univ _) (by rw [y₀.off _ h];exact mul_ne_zero y u)
      j (mem_univ _) (by rw [y₀.off _ n];exact mul_ne_zero y v)
  have e := x.prices i (mem_univ _) k b (by rw [g i h];exact mul_ne_zero u m)
  have a := x.prices j (mem_univ _) k b (by rw [g j n];exact mul_ne_zero v m)
  omega

end Input


end
end FastLDMI.Dale
