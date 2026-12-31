import PITPlan
import ModelEnum

/-!
# Deterministic PIT for fixed sums of bounded-coefficient-rank determinants

The entry point is BoundedRank.fixed_sum_pit. Its witnesses are a
dimension-independent initialization, a closed arithmetic program for
each input shape and field, a direct rational program, and two polynomials.
The decision bit, work and scalar peak of each execution are inseparable.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank
open PIT Algorithm
open scoped Classical

namespace PIT

abbrev FieldProgram (s : ℕ) :=
  ∀ (K : Type) [Field K] (m n : ℕ), Code K (Problem s m n K) ℕ

abbrev RatProgram (s : ℕ) :=
  ∀ (m n : ℕ), Code ℚ (Problem s m n ℚ) ℕ

def Programs {s : ℕ} (alg : FieldProgram s) (rat : RatProgram s) (T : Polynomial ℕ) : Prop :=
  (∀ (K : Type) [Field K] m n,
    (alg K m n).leaves ≤ (alg K m n).work ∧ (alg K m n).work ≤ T.eval (m+n)) ∧
  ∀ m n, (rat m n).leaves ≤ (rat m n).work ∧ (rat m n).work ≤ T.eval (m+n)

end PIT

/-- Fix s and d. An input p gives s arbitrary weights, s arbitrary
constant matrices and s families of n variable coefficients of orders
at most m. The flags select the active rows and columns independently for
each term. Use PIT.full when the orders agree.
Only the variable coefficients have a rank promise. The answer is 1
exactly for a formal polynomial identity, in every characteristic.

The initialization, programs and polynomials are fixed before the input.
The bound T includes dimension calculations, scalar operations, scalar
tests, address arithmetic, scans, array accesses and loop control. All
counter bit lengths are bounded by the same execution time. In the
rational clause every scalar and the unreduced pairs and gcd remainders
inside field operations have polynomial bit length. No precision
parameter is needed to run either program. -/
theorem fixed_sum_pit (s d : ℕ) :
    ∃ (t : Config s d) (e : Startup) (T B : Polynomial ℕ)
      (alg : FieldProgram s) (rat : RatProgram s),
      CorrectData t ∧ alg = fieldCode t ∧ rat = ratCode t ∧
      Initializes t e T ∧ Programs alg rat T ∧
      (∀ (K : Type) [Field K] (m n : ℕ) (p : Problem s m n K),
        ∃! z : Outcome ℕ, runField (alg K m n) p = z ∧
          (e.run m n).steps + z.steps ≤ T.eval (m+n) ∧
          fieldCounters (alg K m n) p z ∧
          (ValidInput d p → z.value = if polynomial p = 0 then 1 else 0)) ∧
      (∀ (m n : ℕ) (p : Problem s m n ℚ),
        ∃! z : Outcome ℕ, (rat m n).run p = z ∧
          (e.run m n).steps + z.steps ≤ T.eval (m+n) ∧
          Counters (rat m n) p z ∧
          (ValidInput d p → z.value = if polynomial p = 0 then 1 else 0) ∧
          BitBound (payload p.2) z (B.eval (m+n+payload p.2)) ∧
          ∀ H : ℕ, BatchBits H p.2 → BitBound H z (B.eval (m+n+H))) := by
  obtain ⟨t,cfg⟩ := chooseData s d
  obtain ⟨e,T,B,init,time,bits⟩ := plan t
  refine ⟨t,e,T,B,fieldCode t,ratCode t,cfg,rfl,rfl,init,?_,?_,?_⟩
  · constructor
    · intro K _ m n
      exact ⟨Code.leaves_le_work _,(PIT.field_work t K m n).trans
        ((Nat.le_add_right _ _).trans ((Nat.le_add_left _ _).trans (time m n)))⟩
    · intro m n
      exact ⟨Code.leaves_le_work _,(rat_work t m n).trans
        ((Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans (time m n)))⟩
  · intro K _ m n p
    refine ⟨_,⟨rfl,?_,PIT.field_counters t p,fun h => PIT.field_correct cfg h⟩,
      fun _ h => h.1.symm⟩
    exact (Nat.add_le_add_left ((field_spec t p).2.trans (Nat.le_add_right _ _)) _).trans
      (time m n)
  · intro m n p
    have peak (H : ℕ) (h : BatchBits H p.2) :
        BitBound H ((ratCode t m n).run p) (B.eval (m+n+H)) := by
      have u := (rat_spec t (p := p) h.height).2
      exact bitBound_of_peak ((Nat.add_le_add_right
        (Nat.mul_le_mul_left 2 (Nat.add_le_add_left u H)) 3).trans (bits m n H))
    refine ⟨_,⟨rfl,?_,rat_counters t p,fun h => rat_correct cfg h,
      peak _ (payload_bound p.2),peak⟩,fun _ h => h.1.symm⟩
    have h := (Code.steps_le_work (ratCode t m n) p).trans (rat_work t m n)
    exact (Nat.add_le_add_left (h.trans (Nat.le_add_left _ _)) _).trans (time m n)

end BoundedRank

#print axioms BoundedRank.fixed_sum_pit
