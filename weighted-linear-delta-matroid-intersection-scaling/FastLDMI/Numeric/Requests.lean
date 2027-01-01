import FastLDMI.Numeric.Select
import FastLDMI.Core.Origin

/-!
# Interface between the numerical and physical parts of a digit

All instructions have a single input state, an output state and a running
time. The three coordinates of a face are mathematical views of the physical
state. The numerical program reads only live bits, size and width tables.
The cache invariant may depend on the tree. Correctness requirements on
the physical routines are stated separately from their executions.
-/

open Finset LDMI LDMI.Check
open scoped symmDiff

namespace FastLDMI.Numeric

open Scaling

structure Face (T I K : Type) where
  chart : Chart T I K
  origin : Finset I
  marks : I → Mark

structure Views (T V I K X : Type) where
  face : X → Face T I K
  size : X → V → ℕ
  answer : X → V → ℕ
  ok : Tree T V → X → Prop

/-- The first component of any request is the current tree. A width query
already includes incident-edge bounds and any externally imposed ceiling.
The query returns a common width or one width per selected vertex. -/
inductive Request (T V : Type)
  | reset
  | watch
  | batch
  | maximum
  | consume (marked : Bool)
  | prepare (ceiling : ℕ)
  | release
  | sizes
  | width (P : Finset V) (individual : Bool) (upper : V → Option ℕ)
  | raise (P : Finset V) (individual : Bool) (d : V → ℕ) (δ : T → ℤ)
  | align (target : Tree T V)

abbrev Operation (T V X : Type) :=
  ((Tree T V × Request T V) × X) → X → ℕ → Prop

variable {T V I K X : Type}

/-- Functionality includes the time of a physical call. -/
def Deterministic (run : Operation T V X) :=
  ∀ {u x y a b}, run u x a → run u y b → x = y ∧ a = b

namespace Face

variable (x : Face T I K)

def reset : Face T I K := {x with marks := fun i => .restart (x.marks i).z}

def raise (δ : T → ℤ) : Face T I K := {x with chart := x.chart.priceUp δ}

variable [DecidableEq I]

/-- An observation restricted to a mask of real pairs. -/
def watch (s : Finset I) : Face T I K :=
  ⟨{x.chart with fee := fun i => x.chart.fee i +
      if i ∈ s ∧ (x.marks i).fresh (Bits.flag x.origin i) then 4 else 0},
    x.origin, fun i => if i ∈ s then Chart.record x.marks x.origin i else x.marks i⟩

variable [DecidableEq T]

def pivot (B : Mat (Axes T I) K) (t : Finset T) (d : Finset I) :
    Face T I K := ⟨x.chart.forward B t d 0, x.origin ∆ d, x.marks⟩

def markedPivot (B : Mat (Axes T I) K) (t : Finset T) (d : Finset I) :
    Face T I K :=
  ⟨x.chart.forward B t d 4, x.origin ∆ d, Chart.record x.marks (x.origin ∆ d)⟩

variable [Fintype T] [Fintype I] [Field K]

/-- The upper-band trace explicitly threads support and observations through
every successful search, including the one before the first restart. -/
inductive Marked (D : Data T I) : Face T I K → Cap → Face T I K → Report → Prop
  | finish {x : Face T I K} {q} (done : x.chart.live = ∅) :
      Marked D x q x (stop 0)
  | failed {x : Face T I K} {q} (done : x.chart.stopped) :
      Marked D x q x (lastTry q)
  | more {x y : Face T I K} {q : Cap} {t d B g s}
      (step : x.chart.Step t d B) (sat : x.chart.saturated t d)
      (gain : t.card = 2*g) (pos : 0 < g) (size : g ≤ q.goal)
      (short : g < q.goal → x.chart.exhaustedAt t d (Chart.capBound D q))
      (tail : Marked D (x.markedPivot B t d) (Chart.afterCap q g) y s) :
      Marked D x q y (addStep q d.card g s)

theorem Marked.batch {D : Data T I} {x y : Face T I K} {c r}
    (h : Marked D x c y r) (four : D.charge = 4) :
    Chart.Batch D x.chart c y.chart r := by
  induction h with
  | finish done => exact .finish done
  | failed done => exact .failed done
  | more step sat gain pos size short _ ih =>
    refine .more step sat gain pos size short ?_
    rw [four]
    exact ih

/-- Rule 3 changes support without perturbing any price between the move
and maximum consumption. -/
def Maximum (y : Face T I K) : Prop :=
  ∃ B t d, x.chart.Step t d B ∧ x.chart.maximum t d ∧ y = x.pivot B t d

/-- Ordinary tail consumption or a negative test. Only actual real pairs
may be observed on this call. An unmarked call has an empty mask. -/
def Consume (marked : Bool) (y : Face T I K) : Prop :=
  (x.chart.stopped ∧ y = x) ∨
    ∃ B t d s, x.chart.Step t d B ∧ t.card = 2 ∧ s ⊆ d ∧
      (marked = false → s = ∅) ∧ y = (x.pivot B t d).watch s

/-- Opening a pending part may change the chosen realization at the same
price. Preparation may observe any newly exposed pairs. A saved bit
can differ from the previous proof-only realization, so these pairs
need not lie in the exchange between the two realizations.
Releasing a cache at a period boundary does not observe any pairs. -/
def Open (observations : Bool) (y : Face T I K) : Prop :=
  y = x ∨ ∃ B d s, x.chart.Step ∅ d B ∧
    (observations = false → s = ∅) ∧ y = (x.pivot B ∅ d).watch s

end Face

namespace Tree

variable (B : Tree T V)

def shorten (d : V → ℕ) : Tree T V :=
  {B with len := fun e => B.len e - (d (B.src e) + d (B.dst e))}

def Legal (d : V → ℕ) :=
  ∀ e ∈ B.edges, d (B.src e) + d (B.dst e) ≤ B.len e

def prices (d : V → ℕ) (i : T) : ℤ := d (B.pos i)

variable [Fintype T] [Fintype I] [Field K] [DecidableEq T]

/-- The gap of a feasible pair at a single vertex. -/
def AtGap (S : Chart T I K) (v : V) (g : ℤ) : Prop :=
  ∃ i j f, i ≠ j ∧ B.pos i = v ∧ B.pos j = v ∧
    S.valid {i,j} f ∧ S.gap {i,j} f = g

/-- A trial result. If the external cap is attained, no witness is required
at that cap. For a common trial, one obstruction anywhere suffices. -/
structure Width (S : Chart T I K) (P : Finset V) (individual : Bool)
    (upper : V → Option ℕ) (d : V → ℕ) : Prop where
  off : ∀ v, v ∉ P → d v = 0
  pos : ∀ v ∈ P, 0 < d v
  bound : ∀ v ∈ P, ∀ a, upper v = some a → d v ≤ a
  safe : ∀ v ∈ P, ∀ g, B.AtGap S v g → 2*(d v : ℤ) ≤ g
  localEvent : individual = true →
    ∀ v ∈ P, upper v = some (d v) ∨ B.AtGap S v (2*(d v : ℤ))
  shared : individual = false → ∀ i ∈ P, ∀ j ∈ P, d i = d j
  event : individual = false →
    ∃ v ∈ P, upper v = some (d v) ∨ B.AtGap S v (2*(d v : ℤ))

end Tree
end FastLDMI.Numeric
