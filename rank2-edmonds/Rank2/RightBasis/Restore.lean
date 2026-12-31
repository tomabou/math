import Rank2.RightBasis.Span

/-! A suffix spanning family preserves all greedy comparisons at
a retained index, whereas arbitrary bases need not do so. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.RightBasis
open Pencil
variable {n p m d : ℕ} {K : Type} [Field K]

def thin (a : Data n p m K) (e : Fin d → Fin m) : Data n p d K :=
  (a.1,a.2.1 ∘ e,a.2.2 ∘ e)

def Lift (e : Fin d → Fin m) (t : Support d) (s : Support m) :=
  ∀ i, s i = true ↔ ∃ j, e j = i ∧ t j = true

def suffix (e : Fin d → Fin m) (i : Fin m) : Support d := fun j => decide (i ≤ e j)

def Spans (a : Data n p m K) (e : Fin d → Fin m) :=
  ∀ i, col a i ∈ space (thin a e) (suffix e i)

variable {a : Data n p m K} {e : Fin d → Fin m} {s : Support m} {t : Support d}

theorem space_mono (a : Data n p m K) {s u : Support m} (h : s ≤ u) :
    space a s ≤ space a u :=
  space_le fun _ hi => col_mem (Support.of_true h hi)

theorem thin_le (a : Data n p m K) (h : ∀ j, t j = true → s (e j) = true) :
    space (thin a e) t ≤ space a s :=
  space_le fun j hj => col_mem (h j hj)

theorem Lift.rank_eq (a : Data n p m K) (h : Lift e t s) :
    rank a s = rank (thin a e) t := by
  refine RightBasis.rank_eq rfl (le_antisymm (space_le ?_) (thin_le a ?_))
  · intro i hi
    obtain ⟨j,rfl,hj⟩ := (h i).mp hi
    exact col_mem (a := thin a e) hj
  · exact fun j hj => (h _).mpr ⟨j,rfl,hj⟩

theorem Spans.full (h : Spans a e) :
    rank a (Support.all m) = rank (thin a e) (Support.all d) :=
  rank_eq rfl (le_antisymm (space_le fun i _ =>
    space_mono _ (Support.le_all _) (h i)) (thin_le _ fun _ _ => rfl))

theorem Spans.front (h : Spans a e) (he : StrictMono e) (hs : Lift e t s) (k : Fin d) :
    rank a (Support.front s (e k)) ≤ rank (thin a e) (Support.front t k) := by
  refine rank_le rfl (space_le fun i hi => ?_)
  rcases lt_trichotomy i (e k) with hl|rfl|hg
  · obtain ⟨j,rfl,hj⟩ := (hs i).mp (by simpa [Support.front,hl] using hi)
    exact col_mem (a := thin a e) (i := j) (by simp [Support.front,he.lt_iff_lt.mp hl,hj])
  · simp [Support.front] at hi
  · refine space_mono _ ?_ (h i)
    intro j
    by_cases hj : i ≤ e j
    · have hk := he.lt_iff_lt.mp (hg.trans_le hj)
      simp [Support.front,hk,not_lt.mpr hk.le]
    · simp [suffix,hj]

theorem Spans.restore (h : Spans a e) (he : StrictMono e) (hs : Lift e t s)
    (ht : First (thin a e) t) : First a s := by
  refine ⟨(hs.rank_eq a).trans (ht.1.trans h.full.symm),fun i hi => ?_⟩
  obtain ⟨k,rfl,hk⟩ := (hs _).mp hi
  exact lt_of_le_of_lt (h.front he hs k) ((ht.2 k hk).trans_eq h.full.symm)

end Rank2.RightBasis
