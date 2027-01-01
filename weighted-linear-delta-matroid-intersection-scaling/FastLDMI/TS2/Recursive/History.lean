import FastLDMI.TS2.Recursive.Request
import FastLDMI.Canopy.Main

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Recursive

open Tier.Panel Numeric.Entry Numeric.Entry.Code

abbrev Face (i : ℕ) (K : Type) := Numeric.Face (Nodes i) (Fin i) K
abbrev ChartMat (i : ℕ) (K : Type) := Mat (Space i) K

variable {i : ℕ} {K : Type} [Field K]

/-- The extra information at an ordinary handoff is just one
block-diagonal matrix. The other objects are proof witnesses. -/
def Link (y : Face i K) (g : PairTable i K) (z : Canopy (Fin (rows i)) (Fin i) K) :=
  ∃ (k : ℕ) (s : Fin k → Unroll.Event (Space i) K) (U : Finset (Space i))
      (w : Unroll.Path (plant y.chart) U s) (d : Harvest.Slot (Fin (rows i)) k)
      (B : Matrix (Space i) (Space i) K),
    Harvest.Closed w B ∧ z = Harvest.finished d w B ∧
      g = (w.L 0).submatrix (inr : Labels i → Space i) inr

structure Reached (A : ChartMat i K) (y : Face i K) : Prop where
  anchor : Anchor A y
  endstate : y.chart.live = ∅
  all : y.origin = univ
  alt : Alt y.chart.mat

inductive History (A : First.M i K) :
    ChartMat i K → List (PairTable i K) → Prop where
  | start (h : 0 < rows i) (l : ℤ) (c : Fin i → ℤ) :
    History A (First.result h (A,l,c)).mat []
  | step {B : ChartMat i K} {L : List (PairTable i K)}
      {y : Face i K} {g : PairTable i K} {z : Canopy (Fin (rows i)) (Fin i) K}
      (last : History A B L) (endstate : Reached B y) (jump : Link y g z)
      {u : Fin i → Bool} (whole : Scaling.support u = univ) (c : Fin i → ℤ) :
    History A (Carry.result (z,u,c)).mat (g::L)

abbrev Log (i : ℕ) (K : Type) := Store (Space i) K × List (PairTable i K)

def Logged (A : First.M i K) (r : Fin i → ℕ) (h : ℕ) (p : Log i K) :=
  p.2.length ≤ h ∧ ∃ (B : ChartMat i K) (y : Face i K),
    History A B p.2 ∧ Reached B y ∧ Ordinary y p.1 ∧
      ∀ d e : Finset (Fin i), (∑ j ∈ d, r j) < (∑ j ∈ e, r j) →
        (∑ j ∈ e, y.chart.fee j) < (∑ j ∈ d, y.chart.fee j)

abbrev Logger (i : ℕ) (K : Type) :=
  Scaling.Task (First.M i K × (Fin i → ℕ)) (Log i K)

structure Logging (p : Logger i K) (N h price : ℕ) : Prop where
  det : Scaling.Task.Deterministic p
  run : ∀ {A : First.M i K}, Alt A → First.isolated A → (∀ d, Complete A d ↔ d = univ) →
    ∀ r : Fin i → ℕ, (∀ j, r j ≤ N) →
      ∃ y, Scaling.Task.Under p (A,r) y price ∧ Logged A r h y

end Recursive

end
end FastLDMI.TS2
