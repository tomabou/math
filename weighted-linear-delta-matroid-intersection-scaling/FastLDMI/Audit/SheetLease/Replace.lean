import FastLDMI.Audit.SheetLease.Heap
import FastLDMI.Execution.Steps.Array

/-! # Every matrix-directory store installs one freshly allocated row -/

open Matrix Finset LDMI
namespace FastLDMI.Audit.SheetLease
open Arbor Unroll Shear Mutation Steps
noncomputable section

set_option maxHeartbeats 150000
variable {V W K : Type} [DecidableEq V] [Field K]


abbrev Edits (V W K : Type) := List (V × (W → K))

structure Update (V W K : Type) where
  value : Matrix V W K
  events : List Steps.Event
  writes : Edits V W K

def Update.Correct (u : Update V W K) (A : Matrix V W K) (p : Pulse (Matrix V W K)) :=
  u.value = p.val ∧ u.events.length = p.time ∧
  ∀ H : History V (W → K), H.Shows A → (H.follow u.writes).Shows u.value

def write (A : Matrix V W K) (j : V) (r : Evaluation (W → K)) : Update V W K :=
  let B := Function.update A j r.value
  ⟨Matrix.of B,[.load,.load,.fetch,.jump] ++ r.events ++
    [.jump,.load,.load,.load,.store,.jump,.load],[(j,r.value)]⟩

omit [Field K] in
/-- A single pointer load, a tabulation, a pointer store. -/
theorem written (A : Matrix V W K) (j : V)
    (build : (W → K) → Pulse (W → K))
    (r : Evaluation (W → K)) (h : r.Emits (build (A j)).val (build (A j)).time) :
    (write A j r).Correct A (do
      let a ← Pulse.read A j
      let u ← build a
      let p ← Pulse.put A j u
      Pulse.ref (Matrix.of p)) := by
  refine ⟨?_,?_,fun H e => H.advance e j r.value⟩
  · simp only [write,Pulse.bind_val,Pulse.read,Pulse.ref_val,Pulse.put,h.1]
  · simp only [write,List.length_append,List.length_cons,List.length_nil,
      Pulse.bind_time,Pulse.read,Pulse.put,Pulse.ref_time,h.2]
    omega

def readAdd (u d : V → K) (i : V) : Evaluation K :=
  let x := u i
  let y := d i
  ⟨x+y,[.load,.load,.fetch,.jump,.load,.load,.fetch,.jump,.load,.load,.field]⟩

def replace (v : Axis V) (A : Matrix V V K) (h : V) (d : V → K) :=
  write A h (Evaluation.array v (readAdd (A h) d))

theorem replaces (v : Axis V) (A : Matrix V V K) (h : V) (d : V → K) :
    (replace v A h d).Correct A (Shear.replace v A h d) := by
  unfold replace Shear.replace
  apply written
  apply Evaluation.array_exact
  exact fun _ => ⟨rfl,rfl⟩

def readMulAdd (u g : W → K) (z : K) (i : W) : Evaluation K :=
  let x := u i
  let y := g i
  let a := y*z
  ⟨x+a,[.load,.load,.fetch,.jump,.load,.load,.fetch,.jump,
    .load,.load,.field,.jump,.load,.load,.field]⟩

def addRow (w : Axis W) (A : Matrix V W K) (j : V) (g : W → K) (z : K) :=
  write A j (Evaluation.array w (readMulAdd (A j) g z))

theorem added (w : Axis W) (A : Matrix V W K) (j : V) (g : W → K) (z : K) :
    (addRow w A j g z).Correct A (do
      let u ← Pulse.read A j
      let a ← Pulse.tab w fun i => do
        let b ← Pulse.read u i
        let c ← Pulse.read g i
        let d ← Pulse.fmul c z
        Pulse.fadd b d
      let p ← Pulse.put A j a
      Pulse.ref (Matrix.of p)) := by
  unfold addRow
  apply written
  apply Evaluation.array_exact
  exact fun _ => ⟨rfl,rfl⟩

variable [DecidableEq K]

def check : List Steps.Event :=
  [.load,.load,.fetch,.jump,.load,.zero,.jump,.load,.branch]

def hit (w : Axis W) (g : W → K) (f : V → K) (j : V) (A : Matrix V W K) : Update V W K :=
  let z := f j
  if z = 0 then ⟨A,check ++ [.load],[]⟩
  else
    let b := addRow w A j g z
    ⟨b.value,check ++ b.events,b.writes⟩

theorem hits (w : Axis W) (g : W → K) (f : V → K) (j : V) (A : Matrix V W K) :
    (hit w g f j A).Correct A (Shear.hit w g f j A) := by
  obtain ⟨a,b,d⟩ := added w A j g (f j)
  simp only [Update.Correct,hit,Shear.hit,Pulse.bind_val,Pulse.read,Pulse.fzero,
    Pulse.test_val,Pulse.test_time,Pulse.bind_time,Pulse.ref_time,Pulse.ref_val,
    decide_eq_true_eq]
  split
  · exact ⟨rfl,rfl,fun _ h => h⟩
  refine ⟨a,?_,d⟩
  rw [List.length_append,b]
  simp only [check,List.length_cons,List.length_nil,Pulse.bind_time,Pulse.read,
    Pulse.ref_time,Pulse.put]
  omega


end
end FastLDMI.Audit.SheetLease
