import GMP.Locality.Complete

/-! A finite certificate for returning one specified optimal mask. -/

namespace GMP.Execution.Locality.Joining

open Finset

variable {L V : Type} [DecidableEq V]

def paired (J : Finset L) : Finset (L × Bool) := J ×ˢ univ

@[simp] theorem mem_paired {i : L × Bool} {J : Finset L} :
    i ∈ paired J ↔ i.1 ∈ J := by simp [paired]

@[simp] theorem count_paired (J : Finset L) :
    (paired J).card = 2 * J.card := by
  rw [paired, card_product]
  simp [Nat.mul_comm]

/-- Both edge occurrences in every selected record must be acyclic. -/
def Best (e : L × Bool → V × V) (J : Finset L) : Prop :=
  Forest e (paired J) ∧ ∀ K, Forest e (paired K) → K.card ≤ J.card

def Certifies (I : Finset ((L × Bool) × Bool)) (e : L × Bool → V × V)
    (J : Finset L) : Prop :=
  ∀ f, Holds I e f → Best f J

variable {I : Finset ((L × Bool) × Bool)} {e f : L × Bool → V × V}
  {J B : Finset L}

theorem Certifies.original (h : Certifies I e J) : Best e J :=
  h e fun _ => ⟨fun _ => rfl, fun _ => rfl⟩

private theorem no_loop {S : Finset (L × Bool)} {i : L × Bool}
    (hf : Forest e S) (h : i ∈ S) : (e i).1 ≠ (e i).2 := by
  intro eq
  obtain ⟨x, hx⟩ := hf {i} (singleton_subset_iff.mpr h) (singleton_nonempty _)
  by_cases ha : (e i).2 = x <;> simp [degree, hits, eq, ha] at hx

variable [DecidableEq L]

theorem Certifies.selected (h : Certifies I e J) :
    paired J ⊆ fixed I (paired J) := by
  intro i hi
  refine mem_fixed.mpr ⟨hi, ?_, ?_⟩
  · by_contra miss
    let f := Function.update e i ((e i).2, (e i).2)
    have hf : Holds I e f := by
      intro j
      by_cases eq : j = i
      · subst j
        simp [f, miss]
      · simp [f, Function.update_of_ne eq]
    exact no_loop (h f hf).1 hi (by simp [f])
  · by_contra miss
    let f := Function.update e i ((e i).1, (e i).1)
    have hf : Holds I e f := by
      intro j
      by_cases eq : j = i
      · subst j
        simp [f, miss]
      · simp [f, Function.update_of_ne eq]
    exact no_loop (h f hf).1 hi (by simp [f])

variable [Fintype V]

def Blocks (I : Finset ((L × Bool) × Bool)) (e : L × Bool → V × V)
    (J : Finset L) : Prop :=
  2 * J.card + 3 ≤ Fintype.card V →
    ∀ B : Finset L, B.card = J.card + 1 → ¬ Forest e (fixed I (paired B))

theorem Certifies.blocks (h : Certifies I e J) : Blocks I e J := by
  intro room B size forest
  have small : (paired B).card < Fintype.card V := by
    rw [count_paired, size]
    omega
  obtain ⟨f, keep, good⟩ := complete_fixed small forest
  have := (h f keep).2 B good
  omega

private theorem restrict_size (k : ℕ) (K : Finset L) (bound : k ≤ K.card) :
    ∃ B ⊆ K, B.card = k := by
  induction k generalizing K with
  | zero => exact ⟨∅, empty_subset _, card_empty⟩
  | succ k ih =>
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < K.card by omega)
    obtain ⟨B, sub, eq⟩ := ih (K.erase i) (by rw [card_erase_of_mem hi]; omega)
    have miss : i ∉ B := fun p => (mem_erase.mp (sub p)).1 rfl
    refine ⟨insert i B, insert_subset hi (fun _ x => (mem_erase.mp (sub x)).2), ?_⟩
    rw [card_insert_of_notMem miss, eq]

theorem characterize :
    Certifies I e J ↔ Forest e (paired J) ∧ paired J ⊆ fixed I (paired J) ∧
      Blocks I e J := by
  refine ⟨fun h => ⟨h.original.1, h.selected, h.blocks⟩, ?_⟩
  rintro ⟨good, chosen, block⟩ f keep
  refine ⟨good.congr (fun _ h => keep.fixed_eq (chosen h)), ?_⟩
  intro K full
  by_contra! gt
  obtain ⟨B, sub, size⟩ := restrict_size (J.card + 1) K gt
  have card : (paired B).card = 2 * J.card + 2 := by
    rw [count_paired, size]
    omega
  have forest : Forest f (paired B) := by
    have positions : paired B ⊆ paired K :=
      fun _ a => mem_paired.mpr (sub (mem_paired.mp a))
    exact fun T hT hn => full T (fun _ t => positions (hT t)) hn
  have small := capacity forest (card_pos.mp (by omega))
  have part : Forest f (fixed I (paired B)) :=
    fun T hT hn => forest T (fun _ t => (mem_fixed.mp (hT t)).1) hn
  exact block (by omega) B size (part.congr fun _ a => (keep.fixed_eq a).symm)

end GMP.Execution.Locality.Joining
