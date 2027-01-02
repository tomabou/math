import NR53.BundleJointStart
import NR53.BundleReuseCards
import NR53.TraceGridDevice
import NR53.AgeProgram
import NR53.ViewExecute
import NR53.BundleScanInitial

/-! Separate the input potential, the cost of the new tree, and the work that depends on this event. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
open Reserve.Recall Skew.Hubs.Guide Classical

section
variable {o : Reserve.Office F} {p : Tablet F} {V : w.afterHubs.Resolution}
  {order : RankMap} {extras : Mem Recall.Label} {b₀ : EventData w}
variable {z₀ : Carried F} {base₀ : Mem ℕ} {ρ : Fin n → ℕ}
variable {π₀ : Alarm.Plan} {rec₀ : Alarm.Record} {pl : Scope.Plate F} {dim : ℕ}
open OrderTree.Log

def jointSpeed (n dim : ℕ) :=
  let g := OrderTree.Log.level n
  explicitRate (logFactor n) g g dim + (g+2)

def holdings (w : Look R x P) (dim : ℕ) (ρ : Fin n → ℕ) :=
  wallet w (logFactor n) ρ * jointSpeed n dim

def charge (n dim d r : ℕ) :=
  fullBudget (logFactor n) d r * jointSpeed n dim +
    85100002 * entryBill n + (n+2)*access (OrderTree.Log.level n) +
    ((n+1)*(logFactor n+1)+(dim+2)*(d+r))

/-! The observable result, the entire ranked scan, and the budget for its successor refer to a single execution. -/
structure FreshRun (w : Look R x P) (dim : ℕ) (ρ : Fin n → ℕ) (base : Mem ℕ)
    (d : Alarm.Record) (v : Delayed.Desk F w.peel.Tops (Fin n))
    (z : Carried F) (cost C : ℕ) : Prop where
  entire : ∃ Z u b t, w.Timetable ρ Z ∧ w.Entire ρ Z n u v b t
  map : z.1 = setup (hopBack x) n (logFactor n)
  next : ∀ y : Look w.peel.hubs (hopBack x) w.peel.parts,
    y.Initialized (w.nextOrder y v) base z ∧
    cost+C*holdings y dim (w.nextOrder y v) ≤
      C*(holdings w dim ρ+charge n dim d.1 (ratePairs n x))

/-! The entry point for a complete visit has exactly the same arguments as a short grid visit. -/
def Serves (p : Code F (Joint F) (Carried F)) (C : ℕ) : Prop :=
  ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
    {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
    {ρ base z} {π : Alarm.Plan} {d : Alarm.Record} {pl : Scope.Plate F} {r : ℕ},
    w.Initialized ρ base z → w.Conforms base → Output π x d →
    (litData (hopBack x).1.1).2.2.1 = shine r pl →
    ∃ v z' t, Returns p (jointAt x n base d z pl r) (cutCarried z') t ∧
      FreshRun w r ρ base d v z' t C

end

/-! The actual frame loader discards the previous normalization coefficients in constant time. -/
section
variable {o : Reserve.Office F} {p : Tablet F} {V : w.afterHubs.Resolution}
  {order : RankMap} {extras : Mem Recall.Label} {b₀ : EventData w}
variable {z₀ : Carried F} {base₀ : Mem ℕ} {ρ : Fin n → ℕ}
variable {π₀ : Alarm.Plan} {d : Alarm.Record} {ds : List Alarm.Record} {pl : Scope.Plate F} {dim : ℕ}
variable {film : Film F} {s₀ s₁ : Pocket F} {y : Look w.peel.hubs (hopBack x) w.peel.parts}
  {z₁ : Carried F} {q₀ : Reel F} {b₁ : Held.Frame F}

def masked (j : Joint F) : Joint F := (trimPrior j.1,j.2)
def openVisit (a : GridScene F) := masked (readFrame a)

/-! One program for the numerical frame, the sparse scan, and the output snapshot. Include both conversions in the time. -/
structure Visits (F : Type) [Field F] [DecidableEq F] where
  step : Code F (Joint F) (Carried F)
  call : Code F (GridScene F) (Pocket F)
  rate : ℕ
  copy : ℕ
  pos : 0 < rate
  act : Serves step rate
  ready : ∀ (a : GridScene F) (z : Carried F) (t : ℕ),
    popSize (openFrame a) = a.2 →
    Returns step (openVisit a) (cutCarried z) t →
    ∃ j, Returns call a (saveFour a.2 z) j ∧ j+2 ≤ t + copy*(a.2+1)

/-! An invocation reads the current and following frames of the film. The invariant permits an unchanged stale scalar column after any number of skips. -/

end

/-! Select either boundary frame of the given film. Reading its handle and its size is included. -/
section
variable {o : Reserve.Office F} {p : Tablet F} {V : w.afterHubs.Resolution}
  {order : RankMap} {extras : Mem Recall.Label}
variable {z₀ : Carried F} {base₀ : Mem ℕ} {ρ : Fin n → ℕ}
variable {π₀ : Alarm.Plan} {d : Alarm.Record} {ds : List Alarm.Record} {pl : Scope.Plate F} {dim : ℕ}
variable {film : Film F} {s₀ s₁ : Pocket F} {y : Look w.peel.hubs (hopBack x) w.peel.parts}
  {z₁ : Carried F} {q₀ : Reel F} {b₁ : Held.Frame F}

def canonical (x : Cabinet F) (n : ℕ) := saveFour n (Front.seed (litData x.1.1) (logFactor n))

/-! The boundary uses the general seed program even when no positive time remains and no next look exists. -/
def boundaryBill (A C n m r : ℕ) := A+A*(r+1)*(C*((n+1)*(m+1))+(n+1))

def Boundary (p : Code F (Film F × ℕ) (Pocket F)) (A C : ℕ) :=
  ∀ {n k : ℕ} {a : Film F} {x : Cabinet F}, Formed n a → Exhibit a k x →
    x.1.1.1.1.1.1 = n →
    (p.run (a,k)).1 = canonical x n ∧ (p.run (a,k)).2 ≤
      boundaryBill A C n x.1.1.1.1.1.2 a.1.2

end

/-! A single collection of uniform programs. The choice is made for the field before any input is read. -/
section
variable {o : Reserve.Office F} {p : Tablet F} {V : w.afterHubs.Resolution}
  {order : RankMap} {extras : Mem Recall.Label} {b₀ : EventData w}
variable {z₀ : Carried F} {base₀ : Mem ℕ} {ρ : Fin n → ℕ}
variable {π₀ : Alarm.Plan} {d : Alarm.Record} {ds : List Alarm.Record} {pl : Scope.Plate F} {dim : ℕ}
variable {film : Film F} {s₀ s₁ : Pocket F} {y : Look w.peel.hubs (hopBack x) w.peel.parts}
  {z₁ : Carried F} {q₀ : Reel F} {b₁ : Held.Frame F}
open Skew.Hubs.EndTime Wedge.Ladder
variable {d' : Alarm.Record}

structure Player (F : Type) [Field F] [DecidableEq F] where
  visit : Visits F
  edge : Code F (Film F × ℕ) (Pocket F)
  A : ℕ
  B : ℕ
  edges : Boundary edge A B

abbrev Feed (F : Type) := Film F × Mem Bool

namespace Player
variable (p : Player F) (a : Feed F)

def transition (i : ℕ) (s : Pocket F) : Pocket F × ℕ :=
  if a.2 i then (s,0) else p.visit.call.run (stepArgs ((a.1,i),s))

def state : ℕ → Pocket F
  | 0 => (p.edge.run (a.1,0)).1
  | i+1 => (p.transition a i (state i)).1

end Player

end

end NR53.Front.Look.ScanEnv
