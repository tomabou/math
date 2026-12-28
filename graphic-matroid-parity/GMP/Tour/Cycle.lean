import GMP.Tour.Tables

/-!
# One circuit on a finite interval

The semantic certificate is that every nonempty successor-closed set is
the whole interval. Walking from any point then enumerates the interval
exactly once. This formulation also applies after contracting all straight
runs in an old tour to single nodes.
-/

namespace GMP.Tour

open Finset

structure Cycle (n : ℕ) (next : ℕ → ℕ) : Prop where
  pos : 0 < n
  bound : ∀ x < n, next x < n
  all : ∀ P : ℕ → Prop, (∃ x < n, P x) → (∀ x < n, P x → P (next x)) → ∀ x < n, P x

def visit (next : ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | i+1 => next (visit next x i)

variable {n i j x y : ℕ} {next : ℕ → ℕ}

@[simp] theorem visit_zero (next) (x : ℕ) : visit next x 0 = x := rfl

@[simp] theorem visit_succ (next) (x i : ℕ) : visit next x (i+1) =
    next (visit next x i) := rfl

namespace Cycle

theorem inside (h : Cycle n next) (hx : x < n) (i : ℕ) :
    visit next x i < n := by
  induction i with
  | zero => exact hx
  | succ i ih => exact h.bound _ ih

theorem length (h : Cycle n next) (hx : x < n) (lt : i < j)
    (eq : visit next x i = visit next x j) : n ≤ j-i := by
  let P := fun z => ∃ r, i ≤ r ∧ r < j ∧ visit next x r = z
  have closed : ∀ z < n, P z → P (next z) := by
    rintro _ _ ⟨r,left,right,rfl⟩
    by_cases more : r+1 < j
    · exact ⟨r+1,by omega,more,rfl⟩
    rw [show j = r+1 by omega] at eq
    exact ⟨i,le_rfl,lt,eq⟩
  have all := h.all P ⟨_,h.inside hx i,i,le_rfl,lt,rfl⟩ closed
  have sub : range n ⊆ (range (j-i)).image (fun t => visit next x (i+t)) := by
    intro z hz
    obtain ⟨r,left,right,rfl⟩ := all z (mem_range.mp hz)
    exact mem_image.mpr ⟨r-i,mem_range.mpr (by omega),by rw [Nat.add_sub_of_le left]⟩
  simpa using (card_le_card sub).trans card_image_le

theorem inj (h : Cycle n next) (hx : x < n) (hi : i < n) (hj : j < n)
    (eq : visit next x i = visit next x j) : i = j := by
  rcases lt_trichotomy i j with lt|same|gt
  · have := h.length hx lt eq
    omega
  · exact same
  have := h.length hx gt eq.symm
  omega

theorem onto (h : Cycle n next) (hx : x < n) (hy : y < n) :
    ∃ i < n, visit next x i = y := by
  have sub : (range n).image (visit next x) ⊆ range n := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (h.inside hx i)
  have full := eq_of_subset_of_card_le sub
    (card_image_of_injOn (fun _ hi _ hj eq => h.inj hx
      (mem_range.mp hi) (mem_range.mp hj) eq)).ge
  obtain ⟨i,hi,eq⟩ := mem_image.mp (show y ∈ (range n).image (visit next x) by rw [full]; exact mem_range.mpr hy)
  exact ⟨i,mem_range.mp hi,eq⟩

theorem round (h : Cycle n next) (hx : x < n) : visit next x n = x := by
  obtain ⟨i,hi,eq⟩ := h.onto hx (h.inside hx n)
  have := h.length hx hi eq
  rw [← eq,show i = 0 by omega,visit_zero]

end Cycle
end GMP.Tour
