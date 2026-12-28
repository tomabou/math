import GMP.Near.Union.Bound

/-!
# Searching a hierarchy of binary unions

The charged routines are `install` and `search`. The laws of the
callback that enumerates a node's own memberships are separate from
the laws of the hierarchy. In particular a callback may keep its own
credit for monotone deletions or color changes.

* `install_spec` pays both allocation and the initial cache credit.
* `search_spec` returns an answer and a valid state. The updated
  credit is included on the left of its work inequality.
* `ready_later` reuses the same cache under deletions and merges.
* `query_charge` separates the fixed price from the charge for a
  successful path. The latter is zero on all negative answers.
-/

namespace GMP.Near.Union

variable {E : Type}

theorem query_charge (W : World E) (A r : ℕ) :
    allowance W A r = 16 + A + if r = 0 then 0 else 3*A*(W.h+1) := by
  by_cases h : r = 0
  · simp [allowance,extra,h]
  simp only [allowance,extra,ite_eq_right h,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
  rw [Nat.mul_left_comm A 3]
  omega

end GMP.Near.Union
