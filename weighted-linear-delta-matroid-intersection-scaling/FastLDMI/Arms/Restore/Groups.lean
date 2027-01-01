import FastLDMI.Arms.Restore.Restart

/-! # Orthogonal spaces of removed parts -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Restore
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B C : Matrix V V K} {D s t u q : Finset V}
    {X Y : Site V K} {J : Set (V → K)} {P L : List (Site V K)}
    {f g r x y z a b w : V → K}


variable {I : Type} [DecidableEq I] {S F U : Finset V}
    {A : I → Site V K} {T M : Finset I} {i j : I} {l : V}


variable {P : Finset I} {N : Finset V} {R : I → Finset V}


theorem Stage.link (p : Stage h B D J X s f) (q : Stage h B D J Y t g)
    (o : Projection B C D J) (a : Y.orth X B)
    (i : Rest X D s f (Star.unitVec K l)) (j : Rest Y D t g y) :
    C l ⬝ᵥ y = 0 := by
  have e := p.orth q o a i j
  rw [Star.unit_dot] at e
  exact e

theorem Stage.space (p : Stage h B D J X s f) (q : Stage h B D J Y t g)
    (o : Projection B C D J) (a : Y.orth X B)
    {H G : Site V K} (b : H.Active h C)
    (i : ∀ x, H.inside x → Rest X D s f x)
    (j : ∀ y, G.inside y → Rest Y D t g y) :
    G.orth H C := by
  intro y m
  apply b.off_of
  intro x k
  rw [dotProduct_comm]
  exact p.orth q o a (i _ k) (j _ m)


variable {Z : I → Finset (Site V K)}
namespace Restart

variable (p : Restart h B C S D F U A T M P N R)
    (lost : Removed h B C D U A T M P N R Z)
include p

theorem old_live (m : i ∈ P) : Stage h B D (heads B D U A M) (A i) ∅ 0 :=
  p.cut.old (mem_sdiff.mp (p.live m)).1 (mem_sdiff.mp (p.live m)).2

theorem active (m : i ∈ P) : (A i).Active h C :=
  p.unused i (mem_sdiff.mp (p.live m)).1 (mem_sdiff.mp (p.live m)).2

theorem via_rest (m : i ∈ M) : i ∈ T \ P :=
  mem_sdiff.mpr ⟨p.cut.via m,fun r => (mem_sdiff.mp (p.live r)).2 m⟩

theorem local_sub (m : i ∈ T) : (A i).zone \ D ⊆ S \ D := fun _ v =>
  mem_sdiff.mpr ⟨p.cut.sub _ m (mem_sdiff.mp v).1,(mem_sdiff.mp v).2⟩

theorem locate (m : l ∈ S \ D) :
    ∃ i ∈ T, l ∈ (A i).zone \ D := by
  obtain ⟨s,t⟩ := mem_sdiff.mp m
  obtain ⟨i,y,w⟩ := mem_biUnion.mp ((mem_union.mp (p.cut.full s)).resolve_left
    (fun n => t (p.cut.finish n)))
  exact ⟨_,y,mem_sdiff.mpr ⟨w,t⟩⟩

include lost
open scoped Classical
theorem network : Network h C (S \ D) id ((T \ P).biUnion Z) := by
  classical
  refine ⟨p.clean,?_,?_,?_,?_⟩
  · intro X m
    obtain ⟨i,v,k⟩ := mem_biUnion.mp m
    exact ((lost i v).sub _ k).trans (p.local_sub (mem_sdiff.mp v).1)
  · intro X m
    obtain ⟨i,v,k⟩ := mem_biUnion.mp m
    exact (lost i v).active _ k
  · intro X m Y n d
    obtain ⟨i,v,k⟩ := mem_biUnion.mp m
    obtain ⟨j,w,l⟩ := mem_biUnion.mp n
    by_cases b : i = j
    · subst j
      exact (lost i v).disjoint _ k _ l d
    exact (p.cut.disjoint _ (mem_sdiff.mp v).1 _ (mem_sdiff.mp w).1 b).mono
      (((lost i v).sub _ k).trans sdiff_subset) (((lost j w).sub _ l).trans sdiff_subset)
  intro X m Y n d
  obtain ⟨i,v,k⟩ := mem_biUnion.mp m
  obtain ⟨j,w,l⟩ := mem_biUnion.mp n
  by_cases b : i = j
  · subst j
    exact (lost i v).orth _ k _ l d
  exact (lost j w).stage.space (lost i v).stage p.project
    (p.cut.orth _ (mem_sdiff.mp v).1 _ (mem_sdiff.mp w).1 b)
    ((lost j w).active _ l) ((lost j w).inner _ l) ((lost i v).inner _ k)

end Restart
end FastLDMI.Arms.Restore
