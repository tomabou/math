import FastLDMI.Global.Join.Geometry

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Recursive

open Tier.Panel

abbrev Labels (i : ℕ) := Fin i ⊕ Fin i
abbrev Nodes (i : ℕ) := Global.Term (Global.rows i) i
abbrev Space (i : ℕ) := Global.Point (Global.rows i) i
abbrev PairTable (i : ℕ) (K : Type) := Matrix (Labels i) (Labels i) K

/-- Compiled chart after the last observation and cache release. -/
structure Result (i : ℕ) (K : Type) where
  face : Numeric.Face (Nodes i) (Fin i) K
  tree : Store (Space i) K
  gauge : PairTable i K
  scalar : K

variable {i : ℕ} {K : Type} [Field K]

def index : Labels i → Fin i := Sum.elim id id

structure Valid (B : PairTable i K) (r : Fin i → ℕ) (y : Result i K) : Prop where
  endstate : y.face.chart.live = ∅
  ordinary : Ordinary y.face y.tree
  alt : Alt y.face.chart.mat
  signed : ∀ d e : Finset (Fin i), (∑ j ∈ d, r j) < (∑ j ∈ e, r j) →
    (∑ j ∈ e, y.face.chart.fee j) < (∑ j ∈ d, y.face.chart.fee j)
  invertible : IsUnit y.gauge.det
  diagonal : ∀ j k, index j ≠ index k → y.gauge j k = 0
  nonzero : y.scalar ≠ 0
  same : Matrix.submatrix y.face.chart.mat (inr : Labels i → Space i) inr =
    y.scalar • (y.gauge * B * y.gaugeᵀ)

/-- Only nonempty *paired* principal sets must be singular. The auxiliary
matrix can use repeated columns or isolated ports. -/
structure Legal (B : PairTable i K) : Prop where
  alt : Alt B
  none : ∀ d : Finset (Fin i), Reg B (d.disjSum d) → d = ∅

abbrev Program (i : ℕ) (K : Type) :=
  Scaling.Task (PairTable i K × (Fin i → ℕ)) (Result i K)

structure Supplies (p : Program i K) (N price : ℕ) : Prop where
  det : Scaling.Task.Deterministic p
  run : ∀ {B : PairTable i K}, Legal B → ∀ r : Fin i → ℕ, (∀ j, r j ≤ N) →
    ∃ y, Scaling.Task.Under p (B,r) y price ∧ Valid B r y

end Recursive

end
end FastLDMI.TS2
