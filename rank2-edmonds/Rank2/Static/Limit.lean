import Rank2.Machine

/-! A syntactic bound on the depth of an execution. It takes the larger
of the two branch costs, even if a branch is impossible in every field.
This is a terminating function of the code alone. -/
set_option autoImplicit false
namespace Rank2.Code

def longest : {A B : Wire} → Code A B → ℕ
  | _,_, .arg | _,_, .fst | _,_, .snd => 0
  | _,_, .seq p q | _,_, .keep p q | _,_, .pair p q => longest p + longest q
  | _,_, .lit _ | _,_, .flag _ | _,_, .number _ | _,_, @Code.addr _ _ _ _ => 1
  | _,_, .isZero p | _,_, .toNat p => longest p + 1
  | _,_, .bounded p _ => longest p + 2
  | _,_, .op o p q => longest p + (longest q + o.cost)
  | _,_, .plus p q | _,_, .minus p q | _,_, .le p q | _,_, .read p q =>
    longest p + (longest q + 1)
  | _,_, .cond p q r => longest p + (1 + max (longest q) (longest r))
  | _,_, @Code.write _ _ _ _ p q r => longest p + (longest q + (longest r + 1))
  | _,_, @Code.tab _ _ _ _ f => ∑ i, (longest (f i) + 2)

variable {A B : Wire} {K : Type} [Field K] [DecidableEq K]

theorem work_le (p : Code A B) (h : K → ℕ) (a : A K) :
    (p.run h a).work ≤ p.longest := by
  induction p <;> simp only [run,Run.pure,Run.step,Run.bind,Run.tab,longest,Nat.add_zero]
  all_goals try exact le_rfl
  all_goals try solve | repeat' first | exact le_rfl | apply Nat.add_le_add | apply_assumption
  case cond p q r hp hq hr =>
    refine Nat.add_le_add (hp _) (Nat.add_le_add_left ?_ _)
    split
    · exact (hq _).trans (le_max_left ..)
    · exact (hr _).trans (le_max_right ..)
  case tab f hf => exact Finset.sum_le_sum fun i _ => Nat.add_le_add_right (hf i _) _

end Rank2.Code
