import Rank2.Reference.Solver
import Rank2.Static.Emit

/-! Direct expansion has a numerical bound for every branch of its
compiled program. A continuation reused by a short-circuit test is
charged in each path that reaches it. -/
set_option autoImplicit false
namespace Rank2.Reference
open Synth Code

variable {n p m c : ℕ} {u v : Solver n p m}

theorem scalar_longest (n p m : ℕ) (t : Tm) : (scalar n p m t).longest ≤ cost t := by
  induction t <;> rw [scalar,cost]
  case var =>
    split
    · exact Rank2.Normal.fetch_longest _
    · simp [longest]
  all_goals simp only [longest,Arith.cost]; omega

theorem test_longest (f : Fml) (hu : u.longest ≤ c) (hv : v.longest ≤ c) :
    (test f u v).longest ≤ price f + c := by
  induction f generalizing c u v with
  | eq s t =>
    rw [test,longest,longest,price]
    have := scalar_longest n p m (difference s t)
    omega
  | yes => simpa only [test,price,Nat.zero_add] using hu
  | no => simpa only [test,price,Nat.zero_add] using hv
  | and f g hf hg =>
    rw [test,price,Nat.add_assoc]
    exact hf (hg hu hv) (hv.trans (Nat.le_add_left ..))
  | or f g hf hg =>
    rw [test,price,Nat.add_assoc]
    exact hf (hu.trans (Nat.le_add_left ..)) (hg hu hv)
  | not f hf => exact hf hv hu

theorem Plan.longest_le (q : Plan n p m) : q.compile.longest ≤ q.meter := by
  induction q with
  | output r => exact le_of_eq (Rank2.Normal.finish_longest r)
  | branch f u v hu hv =>
    exact test_longest f (hu.trans (le_max_left ..)) (hv.trans (le_max_right ..))

theorem solve_longest (n p m : ℕ) (full : Bool) :
    (solve n p m full).longest ≤ meter n p m full :=
  (prepare n p m full).longest_le

end Rank2.Reference
