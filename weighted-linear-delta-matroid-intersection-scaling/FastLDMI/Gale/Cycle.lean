import FastLDMI.Gale.Null

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Gale
open Arms Polar Port
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u : Finset V} {X : I → Site V K} {D E : Finset I}
    {i j k : I} {z v f : V → K}

namespace Orbits
variable {Y : I → Finset V} (a : Orbits h B s X D Y)
include a

theorem vanish (n : j ∈ D) (l : Null B (D.biUnion Y) z) :
    Arms.piece (Y j) z = 0 := by
  classical
  obtain ⟨i,⟨m,e⟩,_⟩ := a.cycle.incoming j n
  let w := Arms.piece (Y j) z
  have hz (x) (t : x ∈ Y i) : (B *ᵥ w) x = 0 := by
    have p : (B *ᵥ z) x = 0 := l.2 _ (mem_biUnion.mpr ⟨i,m,t⟩)
    rw [← a.parts l.1,mulVec_sum,Finset.sum_apply,sum_eq_single_of_mem _ n] at p
    · exact p
    intro k b f
    by_cases y : k = i
    · subst k; exact (a.local_null m l).2 x t
    have g : ¬(X i).feeds (X k) B :=
      fun r => f ((a.cycle.outgoing i m).unique ⟨b,Ne.symm y,r⟩ ⟨n,e⟩)
    exact (a.orth k b i m y).missed g (a.section_off b l) (a.local_set _ m t)
  have key : B (X i).pivot ⬝ᵥ w = 0 := by
    have g := a.broken m
    obtain ⟨u,p,d⟩ := g.detect (fun _ => g.line (a.echo_ne m)) (g.flat _) (a.echo_ne m)
    have y := (a.orth _ n _ m e.1.symm w (a.section_off n l)).dot
      (p.1.mono (a.local_set _ m))
    rw [support_dot p.1 (w := 0) hz,dotProduct_zero] at y
    exact (mul_eq_zero.mp y.symm).resolve_right d
  exact tested (a.test i m j n e) _ (a.local_null n l) (a.zero n l) key

theorem regular : Reg B (D.biUnion Y) := by
  intro z l i
  have e : z = 0 := (a.parts l.1).symm.trans (sum_eq_zero fun _ n => a.vanish n l)
  exact congrFun e i

theorem impossible : False := by
  obtain ⟨i,m⟩ := a.cycle.ne
  obtain ⟨x,n⟩ := a.nonempty m
  have t : (D.biUnion Y).Nonempty := ⟨x,mem_biUnion.mpr ⟨i,m,n⟩⟩
  apply t.ne_empty
  refine a.clean.none _ ?_ ?_ a.regular
  · intro v e
    obtain ⟨j,b,k⟩ := mem_biUnion.mp e
    exact a.sub _ b (a.local_set _ b k)
  intro v e
  obtain ⟨j,b,k⟩ := mem_biUnion.mp e
  obtain ⟨u,x,⟨l,f,g⟩,q⟩ := a.whole _ b _ k
  refine ⟨mem_biUnion.mpr ⟨_,b,u⟩,x,⟨mem_biUnion.mpr ⟨_,b,l⟩,f,g⟩,?_⟩
  rintro y ⟨r,z,w⟩
  obtain ⟨i,h,c⟩ := mem_biUnion.mp r
  have j₀ : i = j := by
    by_contra d
    exact disjoint_left.mp (a.disjoint _ h _ b d) (a.local_set i h c)
      ((a.active _ b).whole v (a.local_set _ b k) y z)
  subst i
  exact q y ⟨c,z,w⟩

end Orbits

namespace Web
variable (a : Web h B s X D)
include a

theorem acyclic (c : Circuit (arc B X) D) : False := by
  obtain ⟨Y,r⟩ := a.choose c
  exact r.impossible

theorem source (n : D.Nonempty) :
    ∃ i ∈ D, ∀ j ∈ D, ¬ arc B X j i := by
  by_contra! bad
  obtain ⟨t,s,c⟩ := Circuit.extract n bad (fun _ _ h => h.1 rfl)
  exact (a.restrict s).acyclic c

theorem sink (n : D.Nonempty) :
    ∃ i ∈ D, ∀ j ∈ D, ¬ arc B X i j := by
  by_contra! bad
  obtain ⟨t,s,c⟩ := Circuit.extract (R := fun i j => arc B X j i) n bad
    (fun _ _ h => h.1 rfl)
  exact (a.restrict s).acyclic c.reverse

end Web


end
end FastLDMI.Gale
