import FastLDMI.Adapt.Pick
import LDMI.Interface

/-! # One comparison of candidates in a pivot search -/

open LDMI
namespace FastLDMI.Candidates
open MM (Result)
noncomputable section

variable {A K : Type} {n k : ℕ}
set_option synthInstance.maxSize 2100
set_option maxRecDepth 3200
set_option maxHeartbeats 260000

inductive Event (n : ℕ) where
  | test (remaining : ℕ)
  | pred (remaining : ℕ)
  | weight
  | row
  | cell (i : Fin n)
  | zero
  | le
  | flip
  | either
  | both
  | branch (take : Bool)
  | move (index : Fin n)
  | restart
  | init
  | tag
  | first

structure Trace (n : ℕ) where
  selected : Fin n
  events : List (Event n)

def Trace.result (l : Trace n) : Result (Fin n) :=
  ⟨l.selected,l.events.length⟩

/-- For each candidate read the two coefficients and two prices.
Each handle load, array read, zero test, Boolean operation and
comparison occurs separately. The left candidate takes ties. -/
def step (z : K → Bool) (q : Fin n → ℤ) (x : Fin n → K)
    (i j : Fin n) : Trace n :=
  let a := x i
  let b := x j
  let c := q i
  let d := q j
  let wins := !z a && (z b || decide (c ≤ d))
  let t := if wins then i else j
  ⟨t,[.row,.cell i,.row,.cell j,.weight,.cell i,.weight,.cell j,
      .zero,.flip,.zero,.le,.either,.both,.branch wins,.move t,.restart]⟩

theorem step_count (z : K → Bool) (q : Fin n → ℤ) (x : Fin n → K) (i j : Fin n) :
    (step z q x i j).events.length = 17 := rfl

variable [Field K] [DecidableEq K] {z : K → Bool} {q : Fin n → ℤ} {x : Fin n → K}

theorem step_value (h : ZeroOracle z) (i j : Fin n) :
    (step z q x i j).selected = if Adapt.preferred q x i j then i else j := by
  have s (a : K) : z a = decide (a = 0) :=
    Bool.eq_iff_iff.mpr ((h a).trans decide_eq_true_iff.symm)
  simp only [step,Adapt.preferred,s,ne_eq,decide_not]

end
end FastLDMI.Candidates
