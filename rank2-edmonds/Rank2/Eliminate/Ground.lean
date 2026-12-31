import Rank2.Eliminate.GroundBound
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Ground decision after elimination

A term may still contain inverses, and the remaining variable symbols
are all set to zero. We test the characteristic-zero computation and
only primes up to the largest integer magnitude it queries. The loop
is bounded by that syntactic computation. The algebraic closures used
to prove necessity do not enter the decision procedure.
-/
set_option autoImplicit false
namespace Rank2.Synth.Eliminate

namespace Ground

def upto (p : Fml) : ℕ → Bool
  | 0 => true
  | b+1 =>
    (if (b+1).Prime then p.eval (same (b+1)) else true) && upto p b

theorem upto_iff (p : Fml) (b : ℕ) :
    upto p b = true ↔ ∀ n ≤ b, n.Prime → p.eval (same n) = true := by
  induction b with
  | zero =>
    constructor
    · intro _ n hn h
      exact (h.ne_zero (Nat.eq_zero_of_le_zero hn)).elim
    · intro _; rfl
  | succ b ih =>
    rw [upto,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨ht,hr⟩ n hn hp
      rcases Nat.eq_or_lt_of_le hn with rfl|h
      · simpa [hp] using ht
      exact hr n (Nat.le_of_lt_succ h) hp
    · intro h
      refine ⟨?_,fun n hn hp => h n (Nat.le_succ_of_le hn) hp⟩
      split
      · next hp => exact h _ le_rfl hp
      · rfl

end Ground

def ground (z : Bool) (p : Fml) : Bool :=
  p.eval (Ground.same 0) && (z || Ground.upto p (Ground.bound p))

theorem ground_iff (z : Bool) (p : Fml) :
    ground z p = true ↔ ∀ (K : Type) [Field K] [DecidableEq K] [IsAlgClosed K],
      (z = true → CharZero K) → p.holds (fun _ : ℕ => (0 : K)) := by
  classical
  rw [ground,Bool.and_eq_true,Bool.or_eq_true,Ground.upto_iff]
  constructor
  · rintro ⟨h₀,h⟩ K _ _ _ hz
    rcases h with h|h
    · have := hz h
      exact (Ground.eval_ok K 0 p).mp h₀
    obtain ⟨n,hn⟩ := CharP.exists K
    apply (Ground.eval_ok K n p).mp
    rcases CharP.char_is_prime_or_zero K n with hp|rfl
    · rcases Nat.lt_or_ge (Ground.bound p) n with he|he
      · rwa [Ground.eval_large p he]
      exact h n he hp
    exact h₀
  · intro h
    refine ⟨(Ground.eval_ok (AlgebraicClosure ℚ) 0 p).mpr
      (h (AlgebraicClosure ℚ) (fun _ => inferInstance)),?_⟩
    by_cases hz : z = true
    · exact Or.inl hz
    right
    intro n _ hn
    have : Fact n.Prime := ⟨hn⟩
    exact (Ground.eval_ok (AlgebraicClosure (ZMod n)) n p).mpr
      (h (AlgebraicClosure (ZMod n)) (fun he => (hz he).elim))

end Rank2.Synth.Eliminate
