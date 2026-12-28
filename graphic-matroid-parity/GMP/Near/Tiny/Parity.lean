import GMP.Near.Tiny.Raw

/-!
# Converting the direction of the strict comparisons

A reversed comparison with y is the complement of comparison
against y+1. The four complements in each column cancel in GF(2).
-/

namespace GMP.Near.Tiny

open GMP.Queries.Digit GMP.Near.Bins

def limit (rev : Bool) (v : ℕ) := if rev then v+1 else v

def val (b : Bool) : Bit := if b then 1 else 0

theorem parity_succ (f : ℕ → Bool) (j : ℕ) :
    val (parity f (j+1)) = val (f j)+val (parity f j) := by
  change val (if f j then !(parity f j) else parity f j) = _
  cases f j <;> cases parity f j <;> simp [val,CharTwo.add_self_eq_zero]

theorem val_cmp (rev : Bool) (x y : ℕ) :
    val (decide (x < limit rev y)) = Tour.cmp rev x y + val rev := by
  cases rev
  · simp [val,limit,Tour.cmp]
  · by_cases h : y < x
    · simp [val,limit,Tour.cmp,h,show ¬x < y+1 by omega,CharTwo.add_self_eq_zero]
    · simp [val,limit,Tour.cmp,h,show x < y+1 by omega]

theorem four_sum (rev : Bool) (r : Radix.Key) (y : ℕ) (z : Bit) :
    val (decide (r.2.2.2 < limit rev y)) + (val (decide (r.2.2.1 < limit rev y)) +
      (val (decide (r.2.1 < limit rev y)) + (val (decide (r.1 < limit rev y)) + z))) =
    Tour.test rev id (Short.four r) y + z := by
  simp only [val_cmp,Tour.test,Short.four,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,id_eq,add_zero]
  generalize Tour.cmp rev r.1 y = a
  generalize Tour.cmp rev r.2.1 y = b
  generalize Tour.cmp rev r.2.2.1 y = c
  generalize Tour.cmp rev r.2.2.2 y = d
  generalize val rev = v
  calc
    _ = a+(b+(c+d))+z+((v+v)+(v+v)) := by ac_rfl
    _ = _ := by simp only [CharTwo.add_self_eq_zero,add_zero]

def col (c : Short.Columns) (j : ℕ) :=
  if j < 4 then axis c.1 j else axis c.2 (j-4)

structure ThirtyTwo (f : ℕ → Bool) (rev : Bool) (r : Radix.Key) (c : Short.Columns) : Prop where
  cmp : ∀ j < 8, ∀ t < 4,
    f (j*4+t) = decide (axis r t < limit rev (col c j))

theorem ThirtyTwo.group {f rev r c} (h : ThirtyTwo f rev r c) (j : ℕ) (lt : j < 8) :
    val (parity f ((j+1)*4)) =
      Tour.test rev id (Short.four r) (col c j) + val (parity f (j*4)) := by
  rw [Nat.succ_mul,parity_succ,parity_succ,parity_succ,parity_succ]
  have first : f (j*4) = decide (r.1 < limit rev (col c j)) := h.cmp j lt 0 (by decide)
  rw [h.cmp j lt 3 (by decide),h.cmp j lt 2 (by decide),h.cmp j lt 1 (by decide),first]
  exact four_sum _ _ _ _

end GMP.Near.Tiny
