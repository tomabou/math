import FastLDMI.Arms.Coordinates.Queue

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Coordinates
open Polar Dag Scalar

variable {I V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {f r : V → K} {A : I → Site V K} {D E : Finset I} {v : V}
    {n m b : ℕ}

/-! # The contact-graph order is a valid simultaneous decomposition -/

variable {M : Fin n → Site V K} {L Z : Finset (Fin n)} {i j k : Fin n}
    {G : Fin n → Fin n → Bool} {a : Fin n → ℕ} {P : List (Site V K)}


theorem Queue.correct (q : Queue M G Z a P m)
    (w : Survey h B s f M L) (c : Match B M L G) (r : Exact G Z a) (y : Z ⊆ L)
    (k : t ⊆ s) (g : ∀ i ∈ Z, (M i).zone ⊆ t)
    (o : ∀ i ∈ L, ¬ Disjoint (M i).zone t → i ∈ Z)
    (l : ∀ v, v ∈ u ↔ v ∈ t ∧ dark M Z v) :
    Poured h B t M Z P u := by
  induction q generalizing t with
  | @stop Z a z =>
    have e : Z = ∅ := by
      by_contra! b
      obtain ⟨i,d,no⟩ := (w.toNetwork.restrict y).source b
      exact done_next z d (r.zero.mpr (fun j n m =>
        no j n ((c _ (y n) _ (y d)).mp m)))
    rw [e] at l ⊢
    have h : u = t := by ext v; simp [l,dark]
    subst u
    exact ⟨.nil _,by simp,by simp [dark]⟩
  | @push Z a i P m z _ ih =>
    obtain ⟨v,b⟩ := next_mem z
    have sub : ∀ j ∈ L, ¬ Disjoint (M j).zone (t \ (M i).zone) → j ∈ Z.erase i := by
      intro j n o'
      refine mem_erase.mpr ⟨?_,o _ n (fun d => o' (d.mono_right sdiff_subset))⟩
      rintro rfl
      exact o' disjoint_sdiff_self_right
    have small : ∀ j ∈ Z.erase i, (M j).zone ⊆ t \ (M i).zone := by
      intro j m l n
      obtain ⟨d,z⟩ := mem_erase.mp m
      exact mem_sdiff.mpr ⟨g _ z n,disjoint_left.mp (w.disjoint _ (y z) _ (y v) d) n⟩
    have rest : ∀ v, v ∈ u ↔ v ∈ t \ (M i).zone ∧ dark M (Z.erase i) v := by
      intro x
      rw [l,mem_sdiff]
      refine ⟨fun z => ⟨⟨z.1,z.2 i v⟩,fun _ m => z.2 _ (mem_erase.mp m).2⟩,?_⟩
      intro z
      refine ⟨z.1.1,fun j m => ?_⟩
      by_cases a : j = i
      · subst j;exact z.1.2
      exact z.2 _ (mem_erase.mpr ⟨a,m⟩)
    have tail := ih (r.remove v) ((erase_subset _ _).trans y) (sdiff_subset.trans k)
      small sub rest
    refine ⟨.cons (w.active _ (y v)) (union_sdiff_of_subset (g _ v)).symm
      (w.split_at (y v) disjoint_sdiff_self_right (sdiff_subset.trans k) ?_) tail.march,?_,
      fun _ m => ((l _).mp m).2⟩
    · intro j n h
      exact fun z => r.zero.mp b j (mem_erase.mp (sub j n h)).2 ((c j n _ (y v)).mpr z)
    intro X
    rw [List.mem_cons,tail.cover]
    constructor
    · rintro (rfl|⟨j,m,rfl⟩)
      · exact ⟨i,v,rfl⟩
      exact ⟨j,(mem_erase.mp m).2,rfl⟩
    rintro ⟨j,m,rfl⟩
    by_cases d : j = i
    · exact Or.inl (by rw [d])
    exact Or.inr ⟨j,mem_erase.mpr ⟨d,m⟩,rfl⟩

end FastLDMI.Arms.Coordinates
