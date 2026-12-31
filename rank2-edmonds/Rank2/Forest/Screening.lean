import Rank2.Forest.Arrives

/-!
# Ordered screening
A single-request pass stops on its first positive decision. Otherwise
every member is examined. The branch cost is the sum over the examined
set; in the stopping branch each such element is at most as large as
the positive element.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Screening
open Code Run
open scoped Classical

structure Reply (I : Type) where
  seen : Finset I
  chosen : Finset I

variable {I K : Type} {F : I → Bool → Prop} {U : Finset I}
    {single e : Bool} {size : I → ℕ} {i : I} {a : Reply I}

def Reply.push (a : Reply I) (i : I) (e : Bool) : Reply I :=
  ⟨insert i a.seen,if e then insert i a.chosen else a.chosen⟩

def Reply.only (i : I) : Reply I := ⟨{i},{i}⟩

structure Correct (single : Bool) (size : I → ℕ) (F : I → Bool → Prop)
    (U : Finset I) (a : Reply I) : Prop where
  tested : a.seen ⊆ U
  found : a.chosen ⊆ a.seen
  pos : ∀ j ∈ a.chosen, F j true
  neg : ∀ j ∈ a.seen, j ∉ a.chosen → F j false
  all : single = false ∨ a.chosen = ∅ → a.seen = U
  small : single = true → a.chosen.Nonempty →
    ∀ j ∈ a.seen, size j ≤ ∑ t ∈ a.chosen, size t
  unit : single = true → a.chosen.card ≤ 1

theorem Correct.empty (single : Bool) (size : I → ℕ) (F : I → Bool → Prop) :
    Correct single size F ∅ ⟨∅,∅⟩ :=
  ⟨Finset.Subset.refl _,Finset.Subset.refl _,by simp,by simp,by simp,by simp,by simp⟩

theorem Correct.only (hi : F i true) :
    Correct true size F (insert i U) (.only i) :=
  ⟨by simp [Reply.only],Finset.Subset.refl _,by simpa [Reply.only] using hi,
    by simp [Reply.only],by simp [Reply.only],by simp [Reply.only],by simp [Reply.only]⟩

theorem Correct.push (ha : Correct single size F U a) (hi : i ∉ U)
    (hle : ∀ j ∈ U, size i ≤ size j) (he : F i e)
    (h : single = true → e = false) :
    Correct single size F (insert i U) (a.push i e) := by
  have ht : i ∉ a.seen := fun hm => hi (ha.tested hm)
  refine ⟨Finset.insert_subset_insert i ha.tested,?_,?_,?_,?_,?_,?_⟩
  · cases e
    · exact ha.found.trans (Finset.subset_insert i _)
    · exact Finset.insert_subset_insert i ha.found
  · intro j hj
    cases e
    · exact ha.pos j hj
    · rcases Finset.mem_insert.mp hj with rfl|hu
      · exact he
      · exact ha.pos _ hu
  · intro j hj hn
    rcases Finset.mem_insert.mp hj with rfl|hu
    · cases e
      · exact he
      · exact (hn (Finset.mem_insert_self ..)).elim
    · apply ha.neg _ hu
      intro hv
      apply hn
      cases e
      · exact hv
      · exact Finset.mem_insert_of_mem hv
  · intro h₀
    have hu : single = false ∨ a.chosen = ∅ := by
      rcases h₀ with hu|hu
      · exact Or.inl hu
      · cases e
        · exact Or.inr hu
        · simp [Reply.push] at hu
    simp only [Reply.push,ha.all hu]
  · intro hs
    rw [h hs]
    change a.chosen.Nonempty → ∀ j ∈ insert i a.seen, size j ≤ ∑ t ∈ a.chosen, size t
    intro hc' j hj
    rcases Finset.mem_insert.mp hj with rfl|hu
    · obtain ⟨j,hj⟩ := hc'
      exact (hle j (ha.tested (ha.found hj))).trans
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj)
    · exact ha.small hs hc' _ hu
  · intro hs
    rw [h hs]
    exact ha.unit hs

def ordered (U : Finset I) (size : I → ℕ) :=
  U.toList.mergeSort fun i j => decide (size i ≤ size j)

theorem ordered_as (U : Finset I) (size : I → ℕ) :
    (ordered U size).toFinset = U ∧ (ordered U size).Nodup ∧
      (ordered U size).Pairwise (fun i j => size i ≤ size j) := by
  have h : (ordered U size).Perm U.toList := List.mergeSort_perm _ _
  refine ⟨by ext; rw [List.mem_toFinset,h.mem_iff,Finset.mem_toList],h.nodup_iff.mpr U.nodup_toList,?_⟩
  simpa only [ordered,decide_eq_true_eq] using
    List.pairwise_mergeSort (le := fun i j => decide (size i ≤ size j))
      (by intro a b c; simpa using (@le_trans ℕ _ (size a) (size b) (size c)))
      (by intro a b; simp [le_total (size a) (size b)]) U.toList

end Rank2.Forest.Screening
