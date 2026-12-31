import Rank2.Internal.ThreeGrid
import Rank2.Priority.Witness

/-! The combinatorial meaning of the reported Boolean vector.
No numerical point is part of the output required by these lemmas. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Pencil
variable {n p m r : ℕ} {K L : Type} [Field K] [Field L] {a : Data n p m K}
    {s t : Support m} {x : Fin m → K}
attribute [local irreducible] rank

def OnMask (x : Fin m → K) (s : Support m) : Prop :=
  ∀ i, x i ≠ 0 ↔ s i = true

theorem OnMask.le (h : OnMask x t) (a : Data n p m K) :
    numeric a (Support.all m) x ≤ rank a t := by
  have ht : masked t x = x := by
    funext i
    by_cases hz : x i = 0 <;> simp [masked,← h i,hz]
  have he := masked_all a t x
  rw [ht] at he
  rw [numeric,he]
  exact numeric_le a t x

theorem first_extend (f : K →+* L) :
    First (extend f a) s ↔ First a s := by simp only [First,rank_extend]

theorem First.least_point (hs : First a s) (ht : OnMask x t)
    (h : numeric a (Support.all m) x = rank a (Support.all m)) : Support.Precedes s t :=
  hs.least (le_antisymm (rank_mono a (Support.le_all t)) (h.ge.trans (ht.le a)))

/-- On every field with at least three elements, take any two
distinct nonzero labels for the selected coordinates. The returned
mask is the lexicographically least support over *all* numerical
maximizers, even those using an unrestricted alphabet. -/
theorem first_iff_point {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (hne : u ≠ v) :
    First a s ↔
    (∃ x : Fin m → K, numeric a (Support.all m) x = rank a (Support.all m) ∧
      OnMask x s ∧ (∀ i, s i = true → x i = u ∨ x i = v)) ∧
    ∀ (y : Fin m → K) (t : Support m), OnMask y t →
      numeric a (Support.all m) y = rank a (Support.all m) → Support.Precedes s t := by
  have yes : ∀ t, First a t → ∃ x : Fin m → K,
      numeric a (Support.all m) x = rank a (Support.all m) ∧
      OnMask x t ∧ (∀ i, t i = true → x i = u ∨ x i = v) := by
    intro t ht
    obtain ⟨x,he,hz,ha⟩ := ht.optimal.two_values hu hv hne
    refine ⟨x,he,?_,ha⟩
    intro i
    constructor
    · exact fun h => by_contra fun j => h (hz i (Bool.eq_false_iff.mpr j))
    · intro hi
      rcases ha i hi with h|h
      · rwa [h]
      · rwa [h]
  constructor
  · exact fun hs => ⟨yes _ hs,fun _ _ ht => hs.least_point ht⟩
  rintro ⟨⟨x,hx,hxs,_⟩,hl⟩
  have ht := first_fold a
  obtain ⟨y,hy,hyt,_⟩ := yes _ ht
  have hst := (hl _ _ hyt hy).antisymm (ht.least_point hxs hx)
  exact hst.symm ▸ ht

end Rank2.Pencil
