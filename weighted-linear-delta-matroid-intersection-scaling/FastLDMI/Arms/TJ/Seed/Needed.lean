import FastLDMI.Arms.TJ.Coat.Finish

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Seed

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {X : Site V K} {L P R : List (Site V K)} {u v b : Finset V}
    {i j : V} {Q : V → ℤ}
open Shield

def Outside (B : Matrix V V K) (s : Finset V) (X : Site V K) :=
  ∃ j ∈ s, j ∉ X.zone ∧ ∀ i ∈ X.zone, X.normal i ≠ 0 → B i j ≠ 0

theorem flow_source (a : Route.Flow h B f s P u) (m : X ∈ P)
    (y : ∀ r, ¬X.off r → hit h B s f r) :
    f X.pivot ≠ 0 ∨ Outside B s X := by
  obtain ⟨i,j,l⟩ := a.clean.binary.mate X.pivot
  have r : i ∈ X.zone := (a.march.member m).1.whole _ (a.march.member m).1.mem _ j
  have e : ¬X.off (Star.unitVec K i) := fun t => by
    have z := t _ r
    simp [l.symm] at z
  have g := y _ e
  clear y
  induction P generalizing s with
  | nil => simp at m
  | cons A P ih =>
    obtain ⟨t,z,b,k,rfl,c,o⟩ := a.step
    rw [Route.reachable z b k c o.clean] at g
    rcases List.mem_cons.mp m with rfl|p
    · have n : Route.Viable h B f X t := (g.resolve_right fun y => by
        obtain ⟨w,l,_,v⟩ := y
        exact disjoint_left.mp c.disjoint r (l (tested_mem v))).1
      rcases n with t|⟨d,h',w,y⟩
      · exact .inl t
      right
      have ex : ∃ q ∈ d, B X.pivot q ≠ 0 := by
        by_contra! t
        exact (show hit h B d (B X.pivot) f from
          ⟨_,Subset.rfl,w,test_swap.mp y⟩).nonzero t
      obtain ⟨q,t,y⟩ := ex
      refine ⟨q,mem_union_right _ (h' t),disjoint_left.mp c.disjoint.symm (h' t),?_⟩
      intro j m n
      rw [c.entries _ m _ (h' t)]
      exact mul_ne_zero n y
    have b' : i ∈ t := (o.march.member p).2.1 r
    have j : A.off (Star.unitVec K i) := by
      intro u m
      have n : A.pivot ≠ i := fun e => disjoint_left.mp c.disjoint z.mem (e.symm ▸ b')
      have w : u ≠ i := fun e => disjoint_left.mp c.disjoint m (e.symm ▸ b')
      simp [n,w]
    rcases ih o p (g.resolve_left (fun y => y.2 j)) with w|⟨l,n,k⟩
    · exact .inl w
    exact .inr ⟨_,mem_union_right _ n,k⟩

end Seed

end
end FastLDMI.Arms.TJ
