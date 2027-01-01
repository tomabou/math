import FastLDMI.Arms.March

/-! # Extracting an ordered sequence from a closed survey -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms
open Polar

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u : Finset V} {f g : V → K}
    {X : I → Site V K} {D E : Finset I} {L : List (Site V K)}

structure Poured (h : V → V) (B : Matrix V V K) (s : Finset V)
    (X : I → Site V K) (D : Finset I) (L : List (Site V K)) (u : Finset V) : Prop where
  march : March h B s L u
  cover : ∀ Y, Y ∈ L ↔ ∃ i ∈ D, X i = Y
  rest : ∀ j ∈ u, dark X D j

namespace Survey
variable (w : Survey h B s f X D)
include w

theorem pour_subset (e : E ⊆ D) (n : t ⊆ s)
    (a : ∀ i ∈ E, (X i).zone ⊆ t)
    (b : ∀ i ∈ D, ¬Disjoint (X i).zone t → i ∈ E) :
    ∃ L u, Poured h B t X E L u := by
  classical
  induction E using Finset.strongInductionOn generalizing t with
  | _ E ih =>
    by_cases m : E.Nonempty
    · obtain ⟨i,k,c⟩ := (w.toNetwork.restrict e).source m
      have d := a i k
      have q : ∀ j ∈ D, ¬Disjoint (X j).zone (t \ (X i).zone) → j ∈ E.erase i := by
        intro j y l
        refine mem_erase.mpr ⟨?_,b j y (fun z => l (z.mono_right sdiff_subset))⟩
        rintro rfl; exact l disjoint_sdiff_self_right
      obtain ⟨R,u,o⟩ := ih _ (erase_ssubset k) ((erase_subset _ _).trans e)
        (sdiff_subset.trans n) (fun j z => by
          obtain ⟨y,m⟩ := mem_erase.mp z
          intro x l
          exact mem_sdiff.mpr ⟨a j m l,disjoint_left.mp (w.disjoint _ (e m) _ (e k) y) l⟩) q
      · refine ⟨X i :: R,u,.cons (w.active _ (e k)) (union_sdiff_of_subset d).symm
          (w.split_at (e k) disjoint_sdiff_self_right (sdiff_subset.trans n) ?_) o.march,?_,?_⟩
        · intro j y z; exact c j (mem_erase.mp (q j y z)).2
        · intro Y
          rw [List.mem_cons,o.cover]
          constructor
          · rintro (rfl|⟨j,m,rfl⟩)
            · exact ⟨i,k,rfl⟩
            exact ⟨j,(mem_erase.mp m).2,rfl⟩
          rintro ⟨j,m,rfl⟩
          by_cases p : j = i
          · exact Or.inl (by rw [p])
          exact Or.inr ⟨j,mem_erase.mpr ⟨p,m⟩,rfl⟩
        intro j y l z
        by_cases p : l = i
        · subst l; exact (mem_sdiff.mp (o.march.sub y)).2
        exact o.rest j y l (mem_erase.mpr ⟨p,z⟩)
    rw [not_nonempty_iff_eq_empty.mp m]
    exact ⟨[],t,.nil _,by simp,fun _ _ _ g => (notMem_empty _ g).elim⟩

theorem pour : ∃ L u, Poured h B s X D L u :=
  w.pour_subset Subset.rfl Subset.rfl w.sub (fun _ m _ => m)

theorem in_cut (p : Poured h B s X D L u) (c : Cross B s t f g) :
    March h B (s ∪ t) L (u ∪ t) := by
  apply p.march.lift c.disjoint
  intro Y m i n j k
  obtain ⟨a,b,rfl⟩ := (p.cover _).mp m
  rw [c.entries _ (w.sub a b n) _ k,c.entries _ (w.sub a b (w.active a b).mem) _ k,
    w.source _ b _ n,mul_comm (f _),mul_assoc]

theorem residue (p : Poured h B s X D L u) (c : Cross B s t f g) :
    Cross B u t 0 0 := by
  refine ⟨c.disjoint.mono_left p.march.sub,fun i m j k => ?_⟩
  simp [c.entries _ (p.march.sub m) _ k,w.off _ (p.march.sub m) (p.rest _ m)]

end Survey
end FastLDMI.Arms
