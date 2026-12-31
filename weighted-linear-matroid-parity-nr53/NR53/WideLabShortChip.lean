import NR53.WideLabShortPaths
import NR53.ReplaceMap

/-! Sparse shear on a scanned mask with an exact cancellation criterion. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Replace.Partial
open Finset Nested
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {n i j k d t : ℕ} {w : Grove} {f : Rule F} {V : Grid F} {b : Bool}
  {r : Change F} {a : Ids} {x : Mem F}

open scoped Classical
def Covers (w : Grove) (i : ℕ) (x : Mem F) :=
  ∀ j, j ∉ w.area i → x j = 0

def Placed (w : Grove) (i : ℕ) (r : Change F) :=
  r.1 ∈ w.area i ∧ Covers w i r.2

def Indexed (w : Grove) (R : Mem (Change F)) :=
  ∀ i < w.count, Placed w i (R i)

def sweep (a : Ids) (r : Change F) (x : Mem F) :=
  scan x (fun k y => store y (a.2 k) (x (a.2 k) + x r.1 * r.2 (a.2 k)))

def applyOne (a : Ids) (r : Change F) (x : Mem F) := sweep a r x a.1

theorem accessed (a : Ids) (r : Change F) (x : Mem F) (j k : ℕ) :
    sweep a r x k j =
      if ∃ u < k, a.2 u = j then x j + x r.1 * r.2 j else x j := by
  classical
  induction k with
  | zero => simp [sweep,scan]
  | succ k h =>
    change store (sweep a r x k) (a.2 k) (x (a.2 k)+x r.1*r.2 (a.2 k)) j = _
    by_cases e : a.2 k = j
    · rw [ite_eq_left (show ∃ u < k+1, a.2 u = j from ⟨k,by omega,e⟩),e,store_same]
    rw [store_other _ _ (Ne.symm e),h]
    have g : (∃ u < k+1, a.2 u = j) ↔ ∃ u < k, a.2 u = j := by
      refine ⟨?_,fun ⟨u,p,r⟩ => ⟨u,by omega,r⟩⟩
      rintro ⟨u,p,r⟩
      have q : u ≠ k := fun v => e (v ▸ r)
      exact ⟨u,by omega,r⟩
    simp only [g]

theorem chip_value (r : Change F) (x : Mem F) (i : ℕ) :
    chip r x i = x i + x r.1 * r.2 i := by
  simp [chip,smul_eq_mul]

theorem applyOne_eq (u : Lists (w.mask i) w.width a) (h : Placed w i r) (x : Mem F) :
    applyOne a r x = chip r x := by
  funext j
  rw [applyOne,accessed,chip_value]
  by_cases c : j ∈ w.area i
  · obtain ⟨p,v⟩ := mem_filter.mp c
    exact ite_eq_left (u.all j (mem_range.mp p) v)
  rw [h.2 j c,mul_zero,add_zero,ite_self]

theorem closed (u : w.Sound) (v : Placed w j r) (p : j < i) (h : i < w.count)
    (l : Covers w i x) : Covers w i (chip r x) := by
  intro k e
  rw [chip_value,l k e]
  rcases u.ordered j i p.le h with a|a
  · rw [v.2 k (fun t => e (a t)),mul_zero,add_zero]
  rw [l r.1 (disjoint_left.mp a v.1),zero_mul,add_zero]

theorem skip {r : Change F} (l : Covers w i x) (a : ¬ w.mask i r.1 = true) :
    chip r x = x := by
  funext k
  rw [chip_value,l r.1 (fun u => a (mem_filter.mp u).2),zero_mul,add_zero]

end NR53.Replace.Partial
