import GMP.Near.Tiny.Debt

/-!
# Charging a globally forbidden candidate

The first such candidate consumes the one unit reserved at the
start of the query. Every later one removes a represented color.
-/

namespace GMP.Near.Tiny.Site

def Merged (a : Site) (s y z n : ℕ) :=
  ∀ j < a.length, a.shade n j = if a.shade s j = y then z else a.shade s j

variable {a : Site} {s y z n x i : ℕ}

theorem Merged.pending_eq (h : a.Merged s y z n) (hy : 0 < y) (hz : 0 < z) :
    a.pending n = a.pending s := by
  ext j
  rw [pending_iff,pending_iff]
  apply and_congr_right
  intro hj
  rw [h j hj]
  split <;> omega

theorem Merged.subset (h : a.Merged s y z n) (hy : 0 < y) (mem : z ∈ a.colors s) :
    a.colors n ⊆ a.colors s := by
  have hz : 0 < z := by
    obtain ⟨j,hj,rfl⟩ := colors_iff.mp mem
    exact (pending_iff.mp hj).2
  intro v hv
  obtain ⟨j,hj,rfl⟩ := colors_iff.mp hv
  rw [h.pending_eq hy hz] at hj
  rw [h j (pending_iff.mp hj).1]
  split
  · exact mem
  exact colors_iff.mpr ⟨_,hj,rfl⟩

theorem Merged.out (h : a.Merged s y z n) (ne : y ≠ z) : y ∉ a.colors n := by
  intro m
  obtain ⟨j,hj,eq⟩ := colors_iff.mp m
  rw [h j (pending_iff.mp hj).1] at eq
  split at eq <;> omega

theorem Merged.less (h : a.Merged s y (nextColor x y) n) (hy : 0 < y)
    (mem : y ∈ a.colors s) (allowed : y ≠ x) (prev : x = 0 ∨ x ∈ a.colors s) :
    a.remaining n (nextColor x y) < a.remaining s x := by
  have nz : 0 < nextColor x y := by unfold nextColor; split <;> omega
  have keep : nextColor x y ∈ a.colors s := by
    unfold nextColor
    split
    · exact mem
    next ne => exact prev.resolve_left ne
  have sub := h.subset hy keep
  rw [remaining,remaining,debt,debt,h.pending_eq hy nz,ite_eq_right nz.ne']
  by_cases eq : x = 0
  · rw [ite_eq_left eq]
    have := Finset.card_le_card sub
    omega
  have diff : y ≠ nextColor x y := by rw [nextColor,ite_eq_right eq]; exact allowed
  have := Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).mpr ⟨_,mem,h.out diff⟩)
  omega

end GMP.Near.Tiny.Site
