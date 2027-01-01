import FastLDMI.Audit.Whole.Equivalence
import FastLDMI.Global.Raw.Controller

/-! # An input-driven operation log for the public instance -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Program
open Envelope Reduction Reduction.Physical
noncomputable section
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 300000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}


/-- Type of the complete mixed log after public dimension setup. -/
abbrev Trace (P : Program) (test : ZeroOracle z) (n x y : ℕ) :=
  letI := test.equality
  Whole.Tape (calls (P.pages K n x y))

/-- The code and its execution rule are independent of any hypotheses
about skew symmetry, integrality of intermediate slots or optimality. -/
def body (P : Program) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (l : P.Trace test n x y) : Prop :=
  letI := test.equality
  Whole.outer (P.pages K n x y) J s l

/-- This form isolates dimension setup so a more detailed setup log
can be composed by substituting its exact cost. -/
theorem physical_iff_body (P : Program) (test : ZeroOracle z)
    {J : IntegerInput n x y K} (h : IsSkew J) (s : LDMI.Result n x y) (t : ℕ) :
    P.Physical test J s t ↔ ∃ l, P.body test J s l ∧
      t = (prepareDims P.degree n x y).ticks + 1 + Whole.ticks l := by
  letI := test.equality
  constructor
  · rintro ⟨u,r,e⟩
    obtain ⟨l,g,rfl⟩ := (Whole.outer_iff (P.pages K n x y) h s u).mpr r
    exact ⟨l,g,e⟩
  · rintro ⟨l,g,e⟩
    exact ⟨_,(Whole.outer_iff (P.pages K n x y) h s _).mp ⟨l,g,rfl⟩,e⟩

def Fixed (P : Program) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (n x y : ℕ),
    (calls (P.pages K n x y)).Deterministic

theorem body_single {P : Program} (d : P.Fixed) {test : ZeroOracle z}
    {J : IntegerInput n x y K} {s r : LDMI.Result n x y} {i j : P.Trace test n x y}
    (a : P.body test J s i) (b : P.body test J r j) : s = r ∧ i = j := by
  letI := test.equality
  exact Whole.outer_single (P.pages K n x y) (d K n x y) a b

end
end FastLDMI.Global.Program
