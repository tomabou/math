import FastLDMI.Arms.Restore.Eliminate
import FastLDMI.Arms.Restore.Discard

/-! # A set of local discarded parts and its complement

A live unused block is left out of this description. Every other block
is either dead and discarded entirely or split by one survey.
-/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Restore
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B C : Matrix V V K} {D s t u q : Finset V}
    {X Y : Site V K} {J : Set (V → K)} {P L : List (Site V K)}
    {f g r x y z a b w : V → K}


variable {W R : Finset V} {L Z : Finset (Site V K)}


structure Lost (h : V → V) (B C : Matrix V V K) (D : Finset V) (J : Set (V → K))
    (X : Site V K) (s : Finset V) (f : V → K) (W R : Finset V)
    (L : Finset (Site V K)) : Prop where
  stage : Stage h B D J X s f
  sub : ∀ Y ∈ L, Y.zone ⊆ X.zone \ D
  active : ∀ Y ∈ L, Y.Active h C
  disjoint : ∀ Y ∈ L, ∀ Z ∈ L, Y ≠ Z → Disjoint Y.zone Z.zone
  orth : ∀ Y ∈ L, ∀ Z ∈ L, Y ≠ Z → Y.orth Z C
  inner : ∀ Y ∈ L, ∀ x, Y.inside x → Rest X D s f x
  outer : ∀ j ∈ R, Rest X D s f (Star.unitVec K j)
  rest : ∀ j, j ∈ R ↔ j ∈ X.zone \ D ∧ dark id L j
  own : ∀ Y ∈ L, ∀ j ∈ R, Y.off (C j)
  input : ∀ Y ∈ L, ∀ j ∈ W, Y.off (C j)

theorem Stage.untouched (p : Stage h B D J X ∅ 0) : X.zone ⊆ X.zone \ D := by
  intro i z
  exact mem_sdiff.mpr ⟨z,fun m =>
    notMem_empty i (p.overlap.symm ▸ mem_inter.mpr ⟨z,m⟩)⟩

theorem Stage.unused (p : Stage h B D J X ∅ 0) (a : X.inside x) :
    Rest X D ∅ 0 x := Rest.zero (a.1.mono p.untouched) a.2

theorem Stage.dead (p : Stage h B D J X ∅ 0)
    (a : X.Active h C) (d : ∀ j ∈ W, X.off (C j)) :
    Lost h B C D J X ∅ 0 W ∅ {X} := by
  refine ⟨p,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa using p.untouched
  · simpa using a
  · simp
  · simp
  · simpa using fun (x : V → K) (y : X.inside x) => p.unused y
  · simp
  · intro j; simp [dark]; tauto
  · simp
  simpa using d

variable {I : Type} {A : I → Site V K} {T : Finset I}

def Remainder (X : Site V K) (D : Finset V)
    (A : I → Site V K) (T : Finset I) (R : Finset V) :=
  ∀ j, j ∈ R ↔ j ∈ X.zone \ D ∧ dark A T j

theorem Reentry.local_loss (p : Reentry h B C D J X s f A T)
    (o : Projection B C D J)
    (b : ∀ j ∈ W, Blocked h B D X s (restore C D j))
    (r : Remainder X D A T R) :
    ∃ L, Lost h B C D J X s f W R L := by
  classical
  refine ⟨T.image A,p.stage,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro Y y
    obtain ⟨i,k,rfl⟩ := mem_image.mp y
    exact p.survey.sub _ k
  · intro Y y
    obtain ⟨i,k,rfl⟩ := mem_image.mp y
    exact p.survey.active _ k
  · intro Y y Z z m
    obtain ⟨i,k,rfl⟩ := mem_image.mp y
    obtain ⟨j,l,rfl⟩ := mem_image.mp z
    exact p.survey.disjoint _ k _ l (fun e => m (congrArg A e))
  · intro Y y Z z m
    obtain ⟨i,k,rfl⟩ := mem_image.mp y
    obtain ⟨j,l,rfl⟩ := mem_image.mp z
    exact p.survey.orth _ k _ l (fun e => m (congrArg A e))
  · intro Y y x n
    obtain ⟨i,k,rfl⟩ := mem_image.mp y
    exact p.inner k n
  · intro j m
    obtain ⟨k,z⟩ := (r _).mp m
    exact p.outer k z
  · intro j
    simp only [r j,dark,forall_mem_image,id_eq]
  · intro Y y j m
    obtain ⟨i,k,rfl⟩ := mem_image.mp y
    obtain ⟨u,z⟩ := (r _).mp m
    exact (p.survey.active _ k).off_of (p.survey.vanish j u z _ k)
  intro Y y j m
  obtain ⟨i,k,rfl⟩ := mem_image.mp y
  exact p.vanish o (fun _ n => restore_away C D j _ (p.stage.sub n)) (b _ m)
    (fun _ a => restore_off (mem_sdiff.mp a).2) k

end FastLDMI.Arms.Restore
