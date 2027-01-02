import NR53.PeelArchive
import NR53.TieLabOldLabels
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Canopy

open NR53 NR53.Phys NR53.Front NR53.Phys.Roll NR53.Phys.Reader.Collect
open NR53.Branched NR53.Wedge NR53.Repair.Actual Old
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l t r s b : ℕ}
  {z : Layer F} {f g y : Replace.Packet F}
  {i j : Fin n} {x : Fin m} {L : ℕ → Set (Fin n)} {J : ℕ → Set (Fin m)}
  {e : Fin m ↪ Fin n} {U V : Set (Fin n)}
open NR53.Phys.Reader
open NR53.Phys.Reader.Collect
open NR53.Wedge.Spin NR53.Wedge.Spin.Fold
variable {xs ys : List (Slip F (Fin n))} {P : ℕ → Set (Fin n)}
  {u v : List (Set (Fin n))}

theorem tiny_sub (h : U ⊆ V) (q : U.Nonempty) (t : Tiny V) : Tiny U := by
  obtain ⟨a,b,rfl⟩ := t
  by_cases d : a ∈ U
  · by_cases y : b ∈ U
    · exact ⟨a,b,Set.Subset.antisymm h (Set.insert_subset d (Set.singleton_subset_iff.mpr y))⟩
    refine ⟨a,a,?_⟩
    ext x
    have m := @h x
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m ⊢
    grind
  refine ⟨b,b,?_⟩
  ext x
  obtain ⟨i,m⟩ := q
  have x₀ := @h x
  have i₀ := h m
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at x₀ i₀ ⊢
  grind

theorem domains (xs : List (Slip F (Fin n))) :
    ((Fold.fold xs).map Slip.domain).Sublist (xs.map Slip.domain) ∧
      ∀ V ∈ xs.map Slip.domain, V ∈ (Fold.fold xs).map Slip.domain := by
  induction xs with
  | nil => exact ⟨.slnil,by simp⟩
  | cons x xs ih =>
    rw [Fold.fold,List.map_cons]
    cases h : Fold.fold xs with
    | nil =>
      rw [h] at ih
      exact ⟨ih.1.cons_cons _,fun _ a => (List.mem_cons.mp a).elim
        (fun t => List.mem_cons.mpr (.inl t)) (fun t => List.mem_cons.mpr (.inr (ih.2 _ t)))⟩
    | cons a ys =>
      rw [h] at ih
      have g := ih.1.cons_cons x.domain
      rw [Fold.insert]
      split
      next c =>
        change List.Sublist (a.domain :: ys.map Slip.domain) _ ∧ _
        refine ⟨ih.1.cons _,?_⟩
        intro V h
        rcases List.mem_cons.mp h with rfl|v
        · exact List.mem_cons.mpr (.inl c.2)
        exact ih.2 _ v
      exact ⟨g,fun _ a => (List.mem_cons.mp a).elim
        (fun t => List.mem_cons.mpr (.inl t)) (fun t => List.mem_cons.mpr (.inr (ih.2 _ t)))⟩


end NR15.Canopy
