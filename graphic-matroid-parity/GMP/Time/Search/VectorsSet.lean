import GMP.Time.Search.SessionExit
import GMP.Time.Search.DeskEnter

/-!
# Representing a single first-coordinate column by its tiny-table unit
-/

namespace GMP.Search.Wire.Vectors

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing GMP.Structures.Generation
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {q : Ink} {x : ℕ} {r w : Bool} {m : Canopy.Store} {b : VEB.Index} {c f n : ℕ}

variable {v : Mini.Kit}

theorem collapse (h : Mini.Kit.Valid n v) (u : i < n) :
    (Mini.unit (v,0,i)).1 = 2^i := by
  have m : 0 < n := (Nat.zero_le _).trans_lt u
  have d := h.unit m u
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_two_pow]
  by_cases l : j < Mini.width n
  · have r := d.read _ ((Nat.div_lt_iff_lt_mul m).mpr l) _ (Nat.mod_lt j m)
    have t : Mini.cell n (j/n) (j%n) = j := by
      unfold Mini.cell
      rw [add_comm]
      exact Nat.mod_add_div ..
    rw [Mini.denotes,t] at r
    rw [Bool.eq_iff_iff,r,decide_eq_true_eq]
    change j/n = 0 ∧ j%n = i ↔ i = j
    constructor
    · rintro ⟨p,q⟩
      rw [Mini.cell,p,q,Nat.mul_zero,zero_add] at t
      exact t
    rintro rfl
    exact ⟨Nat.div_eq_of_lt u,Nat.mod_eq_of_lt u⟩
  have b := d.small.trans_le (Nat.pow_le_pow_right (show 0 < 2 by decide) (le_of_not_gt l))
  have w : n ≤ Mini.width n := Nat.le_mul_of_pos_left _ m
  simp [Nat.testBit_lt_two_pow b,show i ≠ j by omega]

def column (z : Mini.Kit × ℕ × TypeId) :=
  Cost.bind (colIndex.rank z.2) fun i => Mini.unit (z.1,0,i)

theorem column_expr : Expr Bit column := by
  certify_cost [colIndex.ranked,Mini.unit_expr]

def number (r : ℕ) (k : TypeId) := (colIndex.rank (r,k)).1

theorem column_spec (h : Mini.Kit.Valid n v) {r : ℕ} (p : 0 < r)
    (l : r*4 ≤ n) (u : colIndex.valid r k) :
    (column (v,r,k)).1 = 2^number r k ∧
      number r k < n ∧ (column (v,r,k)).2 ≤ 32 := by
  have a : number r k < n := (colIndex.range r k p u).trans_le l
  have c := colIndex.rank_le (r,k)
  change _ ≤ 8 at c
  simp only [column,Cost.bind,Mini.unit_cost]
  exact ⟨collapse h a,a,by omega⟩

end GMP.Search.Wire.Vectors

