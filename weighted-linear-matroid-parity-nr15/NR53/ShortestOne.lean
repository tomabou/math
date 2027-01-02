import NR53.SingleStep

/-! If no further pair can be added without removing a pair, the
only possible augmentations have length at least three. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.Greedy
open Finset Matrix Module
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {e : LocalAxes J S ≃ Fin r}

theorem lower_one (h : Completed A J S) : Lower A J S 1 := by
  intro K T y
  rw [(y.length h).1]
  omega

theorem saturated (h : Completed A J S) (t : ∀ i, Blocked A J i) :
    Lower A J S 3 := by
  intro K T y
  by_contra! z
  obtain ⟨a,b⟩ := y.length h
  have u : J ⊆ K := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  obtain ⟨i,v⟩ := card_eq_one.mp (show (K \ J).card = 1 by omega)
  obtain ⟨k,j⟩ := mem_sdiff.mp (show i ∈ K \ J by rw [v];simp)
  exact ((t i).resolve_left j) (y.1.free.subset (insert_subset k u))

theorem progressed {q : List (Selection p)} (x : Path A J S K T q)
    (same : ∀ y ∈ q, y.card = 1) :
    distance J K = q.length := by
  simpa using (x.same_length (lower_one x.ends.1) same).1

end NR53.Ordinary.Greedy
