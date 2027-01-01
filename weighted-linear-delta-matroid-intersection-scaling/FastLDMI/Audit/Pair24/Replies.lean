import FastLDMI.ServiceFees.Flat

/-! # Joint observations of calls and their exact charges

The argument of a named instruction determines its result and charge together.
The observations below collect that single result, with its own time, in order.
They are a mathematical record of executions and are not input to the program.
-/

open Matrix LDMI LDMI.Check
namespace FastLDMI.ChargePairs
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open ServiceSteps
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 440000
set_option linter.unusedSectionVars false

open Audit.ListingErase Reduction.Physical
variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z}
    {J : IntegerInput n x y K} {s t : LDMI.Result n x y}
    {r : ExecutionLog a test n x y} {q : Roster.Transcript n x y K}

section
variable {m i : ℕ}

abbrev Receipt (m i : ℕ) (K : Type) := Primitive ⊕ (Named m i K × ServiceSteps.Evaluation)

def attach (f : Named m i K → ServiceSteps.Evaluation) : Action m i K → Receipt m i K
  | .inl p => .inl p
  | .inr k => .inr (k,f k)

def detach : Receipt m i K → Action m i K
  | .inl p => .inl p
  | .inr x => .inr x.1

def scalar : Receipt m i K → Option Primitive
  | .inl p => some p
  | .inr _ => none

def calls : Receipt m i K → Option (Named m i K × ServiceSteps.Evaluation)
  | .inl _ => none
  | .inr x => some x

def ticks : Receipt m i K → ℕ
  | .inl _ => 1
  | .inr x => x.2.2.cost

theorem recover (f : Named m i K → ServiceSteps.Evaluation) (w : List (Fine m i K)) :
    ((w.map route).map (attach f)).map (toFine ∘ detach) = w := by
  have e : ((toFine ∘ detach) ∘ attach f) ∘ route = (id : Fine m i K → Fine m i K) := by
    funext j
    change toFine (detach (attach f (route j))) = j
    refine Eq.trans ?_ (toFine_route j)
    cases route j <;> rfl
  rw [List.map_map,List.map_map,e,List.map_id]

theorem breakdown (f : Named m i K → ServiceSteps.Evaluation) (l : List (Action m i K)) :
    (l.map (attach f)).filterMap scalar = l.filterMap ServiceSteps.bare ∧
    (l.map (attach f)).filterMap calls = (l.filterMap named).map (fun k => (k,f k)) := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons h l ih =>
    cases h <;> simp only [List.map_cons,List.filterMap_cons,attach,scalar,calls,ServiceSteps.bare,named,
      ih.1,ih.2,true_and,and_self]

end

def replay (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (w : List (Op n x y K)) :=
  (w.map route).map (attach (method a test n x y))

theorem cost_each (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (v : Op n x y K) :
    ticks (attach (method a test n x y) (route v)) = fee a test n x y v := by
  letI := test.equality
  refine Eq.trans ?_ (route_rate ((machine a).selected K n x y) (install a.property K n x y) v)
  cases route v <;> rfl

theorem costs (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (w : List (Op n x y K)) :
    (replay a test n x y w).map ticks = w.map (fee a test n x y) := by
  rw [replay,List.map_map,List.map_map]
  exact congrArg (fun f => w.map f) (funext (cost_each a test n x y))

structure Exact (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (w : List (Op n x y K)) : Prop where
  input : (replay a test n x y w).map (toFine ∘ detach) = w
  orders : (replay a test n x y w).filterMap scalar = primitives w
  returns : (replay a test n x y w).filterMap calls =
    (invocations w).map (fun k => (k,method a test n x y k))
  each : (replay a test n x y w).map ticks = w.map (fee a test n x y)
  partialSum : (((replay a test n x y w).filterMap calls).map (fun k => k.2.2.cost)).sum =
    namedBill a test n x y w
  total : ((replay a test n x y w).map ticks).sum =
    (primitives w).length + namedBill a test n x y w

theorem replay_exact (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (w : List (Op n x y K)) : Exact a test n x y w := by
  obtain ⟨h,k⟩ := breakdown (method a test n x y) (w.map route)
  have b := costs a test n x y w
  refine ⟨recover _ w,h,k,b,?_,?_⟩
  · rw [replay,k,List.map_map]
    rfl
  · rw [b]
    exact (charges a test n x y w).2

end
end FastLDMI.ChargePairs
