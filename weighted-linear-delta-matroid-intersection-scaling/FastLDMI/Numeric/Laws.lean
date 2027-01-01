import FastLDMI.Numeric.Individual

/-!
# Correctness obligations for individual calls

The laws use a single execution graph for both time and output. They do
not postulate a numerical move, a progress estimate or a running-time
bound. All three are proved using the particular requests of the driver.
An operation defined outside the listed domains need not have a correctness
guarantee there.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric

open Scaling

variable {T V I K X : Type} [Fintype T] [Fintype I] [Field K]
  [DecidableEq T] [DecidableEq V] [DecidableEq I]

structure Valid (A : Mat (Axes T I) K) (b : I → ℤ)
    (B : Tree T V) (x : Face T I K) : Prop where
  origin : x.chart.Origin A x.origin
  signs : x.chart.Signed (marked b (fun i => (x.marks i).z)) x.origin
  lower : x.chart.lower B.cuts
  shape : B.Shape
  odd : B.OddCuts x.chart.live
  aligned : B.Aligned x.chart.live x.chart.price
  feasible : ∃ f, Complete A f

/-- Preconditions exposed to a width or price implementation. The size
filter is used only for individual movements. -/
structure Query (D : Data T I) (B : Tree T V) (x : Face T I K)
    (P : Finset V) (individual : Bool) (c : Option ℕ) : Prop where
  ready : B.Ready x.chart.live
  stopped : x.chart.stopped
  proper : Tree.Proper c
  long : individual = true → c = none
  chosen : ∃ r size, B.Light x.chart.live D.M size ∧
    B.Selection x.chart.live D.M size r P ∧ individual = decide (r = .individual)

/-- The only outputs interpreted by the caller are the new physical state
and, for two requests, a table of scalars in that state. -/
def Respond (W : Views T V I K X) (run : Operation T V X)
    (B : Tree T V) (x : X) (q : Request T V) (C : Tree T V) (R : X → Prop) :=
  ∃ y t, run ((B,q),x) y t ∧ W.ok C y ∧ R y

/-- Every request refers to the same coordinate sets and the same cache
invariant. The initial matrix and prefix costs occur only in the domain
proof for these operations. -/
structure Laws (D : Data T I) (W : Views T V I K X) (run : Operation T V X)
    (A : Mat (Axes T I) K) (b : I → ℤ) : Prop where
  deterministic : Deterministic run
  reset : ∀ {B x}, W.ok B x → Valid A b B (W.face x) →
    Respond W run B x .reset B (fun y => W.face y = (W.face x).reset)
  watch : ∀ {B x}, W.ok B x → Valid A b B (W.face x) →
    (∀ i, ((W.face x).marks i).seen = none) →
    Respond W run B x .watch B (fun y => W.face y = (W.face x).watch univ)
  batch : ∀ {B x}, W.ok B x → Valid A b B (W.face x) →
    Chart.Seen (W.face x).marks (W.face x).origin →
    Respond W run B x .batch B (fun y => ∃ r, Face.Marked D (W.face x) start (W.face y) r)
  maximum : ∀ {B x}, W.ok B x → Valid A b B (W.face x) →
    Respond W run B x .maximum B (fun y => (W.face x).Maximum (W.face y))
  consume : ∀ {B x}, W.ok B x → Valid A b B (W.face x) → ∀ m,
    Respond W run B x (.consume m) B (fun y => (W.face x).Consume m (W.face y))
  prepare : ∀ {B x}, W.ok B x → Valid A b B (W.face x) →
    (W.face x).chart.stopped → ∀ L, 0 < L →
    Respond W run B x (.prepare L) B (fun y => (W.face x).Open true (W.face y))
  release : ∀ {B x}, W.ok B x → Valid A b B (W.face x) →
    Respond W run B x .release B (fun y => (W.face x).Open false (W.face y))
  sizes : ∀ {B x}, W.ok B x → Valid A b B (W.face x) →
    B.Ready (W.face x).chart.live → (W.face x).chart.stopped →
    Respond W run B x .sizes B (fun y => W.face y = W.face x ∧
      B.Light (W.face x).chart.live D.M (W.size y))
  width : ∀ {B x P ind c order}, W.ok B x → Valid A b B (W.face x) →
    Query D B (W.face x) P ind c → (∀ i, i ∈ order) →
    Respond W run B x (.width P ind (B.limit c order)) B (fun y =>
      W.face y = W.face x ∧ B.Width (W.face x).chart P ind (B.limit c order) (W.answer y))
  raise : ∀ {B x P ind c order d}, W.ok B x → Valid A b B (W.face x) →
    Query D B (W.face x) P ind c → (∀ i, i ∈ order) →
    B.Width (W.face x).chart P ind (B.limit c order) d →
    Respond W run B x (.raise P ind d (B.prices d)) (B.shorten d)
      (fun y => W.face y = (W.face x).raise (B.prices d))
  align : ∀ {B x order}, W.ok B x → Valid A b B (W.face x) → (∀ i, i ∈ order) →
    let C := B.normalize (W.face x).chart.live order
    Respond W run B x (.align C) C (fun y => W.face y = W.face x)

end FastLDMI.Numeric
