import FastLDMI.Reduction
import FastLDMI.ReductionSplice

/-!
# Composition with a costed parity program

The outer programs are concrete LDMI.Code values. A middle program can have a
different execution semantics, for example for a data-dependent number of
scaling iterations. Its execution relation remains an explicit parameter of the
composition theorem. There is no constructor assigning a cost to a parity
problem. When the middle program is itself an LDMI.Code value, the composition
relation is proved equivalent to the single code's ordinary trace semantics.
-/

namespace FastLDMI.Reduction
open LDMI

set_option synthInstance.maxSize 1500
set_option maxHeartbeats 1000000

variable {n x y : ℕ} {K : Type} [Field K] [DecidableEq K]

abbrev Relation (n x y : ℕ) (K : Type) :=
  Parity n x y K → Selection n x y → ℕ → Prop

/-- A concrete finite evaluation determines both parts of this observation. -/
def observed {f : Parity n x y K → Selection n x y}
    (c : Code (arithmetic K ℚ) f) : Relation n x y K :=
  Splice.observe c

/-- The composed code passes the retained input by reference while computing
the parity selection. Only the second projection is given to the inner code. -/
def compile {f : Parity n x y K → Selection n x y}
    (c : Code (arithmetic K ℚ) f) :
    Code (arithmetic K ℚ) (fun I : Instance n x y K ℚ =>
      answer (Skew.augment I) (f (supply (Skew.augment I)))) :=
  Splice.assemble (front K n x y) (back K n x y) c

/-- Outer execution with a supplied middle execution relation. The seven
elementary actions are the two projections, three moves and two pair writes
in `compile`. The following theorem derives this count from the interpreter. -/
def Exec (step : Relation n x y K) (I : IntegerInput n x y K) (u : Result n x y)
    (time : ℕ) : Prop :=
  Splice.exec (front K n x y) (back K n x y) step (asRat I) u time

variable {f : Parity n x y K → Selection n x y}

/-- The composed cost is the length of the same concrete trace that produced
the proposed answer. The equivalence holds on all inputs. -/
theorem compile_iff (c : Code (arithmetic K ℚ) f) (I : IntegerInput n x y K)
    (u : Result n x y) (t : ℕ) :
    Exec (observed c) I u t ↔
      ∃ r, (compile c).Exec (asRat I) r ∧ u = r.value ∧ t = r.trace.length :=
  Splice.assemble_iff (front K n x y) (back K n x y) c (asRat I) u t

export Splice (run_limits)

def output (I : IntegerInput n x y K) (g : Selection n x y) :=
  answer (Skew.augment (asRat I)) g

def duration (I : IntegerInput n x y K) (g : Selection n x y) (s : ℕ) :=
  Splice.duration (front K n x y) (back K n x y) (asRat I) g s

theorem duration_le (I : IntegerInput n x y K) (g : Selection n x y) (s : ℕ) :
    duration I g s ≤ s + overhead * inputSize n x y ^ 2 :=
  (Splice.duration_le (front K n x y) (back K n x y) (asRat I) g s).trans
    (Nat.add_le_add_left (front_back_bound K n x y) _)

theorem exec_iff (step : Relation n x y K) (I : IntegerInput n x y K)
    (u : Result n x y) (t : ℕ) :
    Exec step I u t ↔
      ∃ g s, step (problem I) g s ∧ u = output I g ∧ t = duration I g s :=
  Splice.exec_iff (front K n x y) (back K n x y) step (asRat I) u t

def CoreBound (step : Relation n x y K) (P : Parity n x y K) (b : ℕ) : Prop :=
  (∃! z : Selection n x y × ℕ, step P z.1 z.2) ∧
    ∀ g s, step P g s → P.Spec g ∧ s ≤ b

def Correct (step : Relation n x y K) (I : IntegerInput n x y K) (b : ℕ) : Prop :=
  (∃! z : Result n x y × ℕ, Exec step I z.1 z.2) ∧
    ∀ u t, Exec step I u t → IntegerSpec I u ∧ t ≤ b

/-- A pointwise bound is sufficient. In particular, the core may use
additional structural properties proved for this family of parity inputs. -/
theorem transfer_at {step : Relation n x y K} {I : IntegerInput n x y K}
    {b : ℕ} (h : IsSkew I) (hc : CoreBound step (problem I) b) :
    Correct step I (b + overhead * inputSize n x y ^ 2) :=
  Splice.transfer (front K n x y) (back K n x y) (x := asRat I)
    (r := step) (Spec := (problem I).Spec) (Post := IntegerSpec I) hc
    (fun _ s => recover h s) (front_back_bound K n x y)

/-- Transfer any verified core bound, with the exact new dimension and
the original maximum absolute weight. The premise is an execution theorem,
not just a function producing an optimum. -/
theorem transfer {step : Relation n x y K} {B : ℕ → ℕ → ℕ}
    (core : ∀ (P : Parity n x y K) (W : ℕ), Valid P W →
      CoreBound step P (B (Fintype.card (Vtx n x y)) W))
    (I : IntegerInput n x y K) (h : IsSkew I) :
    Correct step I
      (B (Fintype.card (Vtx n x y)) (maxWeight I) + overhead * inputSize n x y ^ 2) :=
  transfer_at h (core _ _ (valid h))

end FastLDMI.Reduction
