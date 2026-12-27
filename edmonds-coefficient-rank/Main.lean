import AlgorithmPlan
import ModelEnum

/-!
# Deterministic commutative rank in polynomial time for fixed coefficient rank

See `BoundedRank.fixed_coefficient_rank`. The preliminary expressions
and all three code families are chosen before the field, dimensions or
coefficients. In the rational clause the input height is quantified
after the unique arithmetic execution.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank
open Algorithm

abbrev FieldAlgorithm :=
  ∀ (K : Type) [Field K] (r c n : ℕ), Code K (Input r c n K) ℕ

abbrev RationalAlgorithm :=
  ∀ (r c n : ℕ), Code ℚ (Input r c n ℚ) ℕ

/-- A bound derived from the syntax alone, counting all primitive leaves
even in unreached branches. Code.steps_le_work bounds every actual run. -/
def SyntaxBound {K X Y : Type} (p : Code K X Y) (a : ℕ) : Prop :=
  p.leaves ≤ p.work ∧ p.work ≤ a

/-- The static bound also applies to every execution, even on input
words that do not represent a valid rational number. -/
theorem SyntaxBound.steps {K X Y : Type} [Field K] [Height K]
    {p : Code K X Y} {a : ℕ} (h : SyntaxBound p a) (x : X) :
    (p.run x).steps ≤ a := (Code.steps_le_work p x).trans h.2

/-- The binary program has no scalar field instructions, even in code
paths which may never be taken. -/
def ProgramBounds (alg : FieldAlgorithm) (rat : RationalAlgorithm) (bin : BinaryAlgorithm)
    (T B : Polynomial ℕ) : Prop :=
  (∀ (K : Type) [Field K] r c n, SyntaxBound (alg K r c n) (T.eval (r+c+n))) ∧
  (∀ r c n, SyntaxBound (rat r c n) (T.eval (r+c+n))) ∧
  ∀ r c n w, SyntaxBound (bin r c n w) (B.eval (r+c+n+w)) ∧ (bin r c n w).NoField

/-- Fix only the maximum rank d of a variable coefficient. The pencil is
A + ∑ Xᵢ Bᵢ. The output is the rank over the fraction field of the
multivariate polynomial ring. The rows r, columns c, number of variables
n, constant matrix A, base field K and answer are unrestricted.

The same time polynomial works for all fields. The second code family
uses the rational field directly and also has a polynomial bit bound
for inputs of at most H bits per entry. Neither arithmetic program needs H.
The third family takes H-bit input words, pays for extending them, and
executes the rational algorithm with Boolean gates and index operations.
The plan computes the loop counts and scalar capacities from dimensions.
The time bounds include this calculation. The peak of each preliminary
run bounds its intermediate natural values.
The closed interpreter gives a unique finite execution record z for the
matrix calculation. Its value, steps and scalar peak come from one run.
Its steps also bound the bit length of each data counter and address. -/
theorem fixed_coefficient_rank (d : ℕ) :
    ∃ (s : Budget d) (L : ℕ) (T B : Polynomial ℕ) (plan : Header.Plan)
      (alg : FieldAlgorithm) (rat : RationalAlgorithm) (bin : BinaryAlgorithm),
      Covers s 1 L ∧ alg = fieldProgram s L ∧ rat = directProgram s L ℚ ∧
      bin = binaryProgram s L ∧ Prepared s L plan T B ∧ ProgramBounds alg rat bin T B ∧
      (∀ (K : Type) [Field K] (r c n : ℕ) (A : Mat r c K) (D : Coeff r c n K),
        ∃! z : Outcome ℕ, runField (alg K r c n) (A,D) = z ∧
          (plan.baseRun r c n).steps + z.steps ≤ T.eval (r+c+n) ∧
          fieldCounters (alg K r c n) (A,D) z ∧
          ((∀ i, (D i).rank ≤ d) → z.value = commRank (pencilMatrix A D))) ∧
      (∀ (r c n : ℕ) (A : Mat r c ℚ) (D : Coeff r c n ℚ),
        ∃! z : Outcome ℕ, (rat r c n).run (A,D) = z ∧
          (plan.baseRun r c n).steps + z.steps ≤ T.eval (r+c+n) ∧
          Counters (rat r c n) (A,D) z ∧
          ((∀ i, (D i).rank ≤ d) → z.value = commRank (pencilMatrix A D)) ∧
          ∀ H : ℕ, InputBits H (A,D) →
            BitBound H z (B.eval (r+c+n+H)) ∧
              BinaryRun bin plan H (A,D) z (B.eval (r+c+n+H))) := by
  obtain ⟨s,L,cover⟩ := cover_exists d 1
  obtain ⟨plan,T,B,prep,time,bits⟩ := plan_exists s L
  refine ⟨s,L,T,B,plan,fieldProgram s L,directProgram s L ℚ,binaryProgram s L,cover,
    rfl,rfl,rfl,prep,?_,?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · intro K _ r c n
      exact ⟨Code.leaves_le_work _,(field_work s L K r c n).trans
        ((Nat.le_add_right _ _).trans ((Nat.le_add_left _ _).trans (time r c n)))⟩
    · intro r c n
      exact ⟨Code.leaves_le_work _,(direct_work s L ℚ r c n).trans
        ((Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans (time r c n)))⟩
    · intro r c n w
      exact ⟨⟨Code.leaves_le_work _,(binary_work s L r c n w).trans
        ((Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans (bits r c n w)))⟩,
        binary_noField s L r c n w⟩
  · intro K _ r c n A D
    refine ⟨_,⟨rfl,?_,field_counters s L (A,D),?_⟩,fun _ eq => eq.1.symm⟩
    · exact (Nat.add_le_add_left ((runField_spec s L (A,D)).2.trans (Nat.le_add_right _ _)) _).trans
        (time r c n)
    · exact fun h => runField_correct (p := (A,D)) cover h
  · intro r c n A D
    refine ⟨_,⟨rfl,?_,direct_counters s L (A,D),?_,?_⟩,fun _ eq => eq.1.symm⟩
    · exact (Nat.add_le_add_left ((direct_time s L (A,D)).trans (Nat.le_add_left _ _)) _).trans
        (time r c n)
    · exact fun h => direct_correct (p := (A,D)) cover h
    · intro H h
      have p := (direct_spec s L H h.height).2.2
      have sumBound := bits r c n H
      refine ⟨?_,binary_run s L h ((Nat.add_le_add_left (Nat.le_add_left _ _) _).trans sumBound)⟩
      exact bitBound_of_peak ((Nat.add_le_add_right
        (Nat.mul_le_mul_left 2 (Nat.add_le_add_left p H)) 3).trans
          ((Nat.le_add_right _ _).trans ((Nat.le_add_left _ _).trans sumBound)))

end BoundedRank

#print axioms BoundedRank.fixed_coefficient_rank
