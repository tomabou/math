import LDMI.Linear
import Mathlib.Tactic.Ring

/-! Principal pivots as coordinate exchanges. The two-point implementation
uses a rank-two correction, including the two pivot rows and columns. -/

open Finset
open scoped symmDiff
namespace LDMI

variable {K V : Type*} [Field K] [DecidableEq V] {A B C : Mat V K}
  {s t : Finset V} {b r : V}

def swapOn (s : Finset V) (x y : V → K) (i : V) := if i ∈ s then y i else x i

omit [Field K] in
@[simp] theorem swap_empty (x y : V → K) : swapOn ∅ x y = x := by ext; simp [swapOn]

omit [Field K] in
theorem swap_comp (s t : Finset V) (x y : V → K) :
    swapOn t (swapOn s x y) (swapOn s y x) = swapOn (s ∆ t) x y := by
  ext i; unfold swapOn; grind

/-- Add the unit coordinate at the end of each pivot column. -/
def col (A : Mat V K) (b i : V) := A i b + basis b i

def pivot (A : Mat V K) (b r : V) : Mat V K := fun i j =>
  A i j + (col A r i * col A b j - col A b i * col A r j) * (A b r)⁻¹

theorem Alt.pivot (a : Alt A) (b r : V) : Alt (LDMI.pivot A b r) where
  diag i := by simp [LDMI.pivot, a.diag, mul_comm]
  skew i j := by unfold LDMI.pivot; rw [a.skew i j]; ring

variable [Fintype V]

/-- Pointwise formulation of the graph map. -/
def Pivot (A : Mat V K) (s : Finset V) (B : Mat V K) : Prop :=
  ∀ x, mv B (swapOn s x (mv A x)) = swapOn s (mv A x) x

theorem Pivot.nil (A : Mat V K) : Pivot A ∅ A := by simp [Pivot]

theorem Pivot.comp (p : Pivot A s B) (q : Pivot B t C) : Pivot A (s ∆ t) C := by
  intro x
  have e := q (swapOn s x (mv A x))
  rwa [p x, swap_comp, swap_comp] at e

theorem Pivot.symm (p : Pivot A s B) (a : Alt A) (c : Alt B) : Pivot B s A := by
  intro y
  let v := swapOn s y (mv B y)
  let w := swapOn s (mv B y) y
  have ort : ∀ x, (∑ i, v i * mv A x i) + (∑ i, x i * w i) = 0 := by
    intro x
    have h := c.orth y (swapOn s x (mv A x))
    rw [p x, ← add_eq_zero_iff_eq_neg, ← sum_add_distrib] at h
    rw [← sum_add_distrib]
    refine Eq.trans (sum_congr rfl ?_) h
    intro i _
    simp only [v,w,swapOn]
    split
    · ring
    · rfl
  change mv A v = w
  ext i
  have e := ort (basis i)
  rw [a.orth, ← neg_inj, neg_zero] at e
  simp [basis] at e
  exact (neg_add_eq_zero.mp e).symm

theorem Pivot.transport (p : Pivot A s B) (u : Finset V)
    (h : Reg B (s ∆ u)) : Reg A u := by
  intro v hv
  let z := swapOn s v (mv A v)
  have hz : Null B (s ∆ u) z := by
    constructor
    · intro i hi
      unfold z swapOn
      split
      · exact hv.2 i (by grind)
      · exact hv.1 i (by grind)
    · intro i hi
      unfold z
      rw [p v]
      unfold swapOn
      split
      · exact hv.1 i (by grind)
      · exact hv.2 i (by grind)
  have hx := h z hz
  intro i
  by_cases hi : i ∈ s
  · have e := mv_zero B hx i
    unfold z at e
    rwa [p v, swapOn, if_pos hi] at e
  · simpa [z,swapOn,hi] using hx i

theorem Pivot.reg (p : Pivot A s B) (a : Alt A) (c : Alt B) (u : Finset V) :
    Reg B u ↔ Reg A (s ∆ u) := by
  constructor
  · intro h
    apply p.transport
    rwa [xor_cancel]
  · exact (p.symm a c).transport _

theorem Alt.dot_col (a : Alt A) (v : V → K) (b : V) :
    ∑ j, col A b j * v j = v b - mv A v b := by
  unfold col
  simp only [add_mul,sum_add_distrib]
  have h : ∑ j, A j b * v j = -mv A v b := by
    rw [mv, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by rw [a.skew i b, neg_mul]
  rw [h]
  simp [basis,sub_eq_add_neg,add_comm]

theorem mv_pivot (a : Alt A) (b r : V) (v : V → K) (i : V) :
    mv (pivot A b r) v i = mv A v i +
      (col A r i * (v b - mv A v b) - col A b i * (v r - mv A v r)) * (A b r)⁻¹ := by
  simp only [mv, pivot, add_mul, sum_add_distrib]
  congr 1
  calc
    _ = ∑ j, (col A r i * (col A b j * v j) - col A b i * (col A r j * v j)) *
              (A b r)⁻¹ := by
            refine sum_congr rfl fun j _ => ?_
            ring
    _ = _ := by
      rw [← sum_mul, sum_sub_distrib, ← mul_sum, ← mul_sum, a.dot_col, a.dot_col]
      rfl

omit [Fintype V] in
theorem swap_pair (b r : V) (hne : b ≠ r) (v z : V → K) (i : V) :
    swapOn {b,r} v z i = v i + (if i = b then z b - v b else 0) +
      (if i = r then z r - v r else 0) := by
  by_cases h : i = b
  · subst i; simp [swapOn,hne]
  by_cases g : i = r
  · subst i; simp [swapOn,h]
  simp [swapOn,h,g]

theorem mv_swap_pair (A : Mat V K) (hne : b ≠ r) (v z : V → K) (i : V) :
    mv A (swapOn {b,r} v z) i = mv A v i + A i b * (z b - v b) + A i r * (z r - v r) := by
  have e := funext (swap_pair b r hne v z)
  rw [e, mv_bump, mv_bump]

theorem pivot_correct (a : Alt A) (e : Edge A b r) : Pivot A {b,r} (pivot A b r) := by
  intro v
  have hn := a.ne e
  let z := swapOn {b,r} v (mv A v)
  let db := mv A v b - v b
  let dr := mv A v r - v r
  have eb : z b - mv A z b = -dr * A b r := by
    unfold z dr
    rw [mv_swap_pair _ hn, a.diag, swap_pair b r hn]
    simp only [ite_true, if_neg hn]; ring
  have er : z r - mv A z r = db * A b r := by
    unfold z db
    rw [mv_swap_pair _ hn, a.diag, a.skew r b, swap_pair b r hn]
    simp only [ite_true, if_neg hn.symm]; ring
  change mv (pivot A b r) z = _
  funext i
  rw [mv_pivot a, eb, er, ← mul_assoc, ← mul_assoc, ← sub_mul, mul_assoc, mul_inv_cancel₀ e]
  unfold z dr db col
  rw [mv_swap_pair _ hn, swap_pair b r hn]
  simp only [basis]
  split <;> split <;> ring

end LDMI
