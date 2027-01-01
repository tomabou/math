import FastLDMI.Numeric.Entry.Apply
import FastLDMI.Numeric.Transfer

/-!
# Integer LDMI from physical operations

The remaining implementation parameters are the physical forest operations,
including their initialization and release. The two entry programs, their
permutations, the numerical driver, the scaling program, and the reductions
to and from arbitrary skew LDMI are fixed.
-/

namespace FastLDMI.Reduction.Physical

open Numeric Numeric.Entry Numeric.Dispatch
open LDMI (inputSize)

set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1200000

variable {K S : Type} {n x y m : ℕ} [Field K] [DecidableEq K]
    {C : StorageOps m (labels n x y) K S} {E : ChartEngine m (labels n x y) K S}
    {u f α build extract query k : ℕ}

def runStorage (C : StorageOps m (labels n x y) K S)
    (E : ChartEngine m (labels n x y) K S) (h : 0 < m) (k : ℕ) (small : k ≤ 256) :=
  stage (reserved (n:=n) (x:=x) (y:=y) (C.entries h) E k small)

def stageCost (d M f α build extract query : ℕ) :=
  StorageOps.cost d build extract +
    (Engine.digitCost d M f α + (query+2 + 2 + 4 + 1) + 1) + 1

def totalBound (N W d M f α build extract query : ℕ) :=
  23 + driverCost d W (stageCost d M f α build extract query) + totalCost * N^2

/-- The same execution supplies the result and elapsed count. The only
dimension constant introduced by the reserve code is k. -/
theorem from_storage (s : C.Spec E u α build extract query)
    (h : 0 < m) (small : k ≤ 256) (pos : 0 < k) (eq : E.n = k * dim n x y)
    (rate : Rate E.data.M E.Q u f)
    {J : IntegerInput n x y K} (hj : IsSkew J) :
    Correct (runStorage C E h k small) J
      (totalBound (inputSize n x y) (maxWeight J) E.n E.data.M f α build extract query) := by
  exact from_numeric (s.det.functional s.engine h) small pos eq rate
    (fun A alt all z => s.laws h A alt ⟨_,all⟩ z) hj

end FastLDMI.Reduction.Physical
