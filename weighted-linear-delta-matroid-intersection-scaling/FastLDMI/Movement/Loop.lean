import FastLDMI.Movement.First
import FastLDMI.Execution.Steps.Micro

/-! # Array visits executed by the finite loop interpreter -/

open LDMI
namespace FastLDMI.Movement
open Steps
noncomputable section

set_option maxHeartbeats 260000
set_option maxRecDepth 2600
set_option linter.unusedSectionVars false
variable {A B C D V W T I K : Type}
open Gliding
variable [DecidableEq W]
open Arbor Polar Motion
open Evaluation
variable [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K] [DecidableEq K]

def Exact (p : Evaluation A) (q : Pulse A) := p.Emits q.val q.time

theorem tab_exact (v : Axis V) (p : V → Evaluation A) (q : V → Pulse A)
    (e : ∀ i, Exact (p i) (q i)) :
    Exact (array v p) (Pulse.tab v q) :=
  array_exact (g := fun i => (q i).val) (c := fun i => (q i).time) v e

def full (v : Axis V) : Evaluation (Finset V) :=
  bitmap v (fun _ => ⟨true,[.literal]⟩)

theorem full_exact [DecidableEq V] (v : Axis V) :
    Exact (full v) (Pulse.mask v (fun _ => Pulse.ref true)) := by
  have h := tab_exact v (fun _ => ⟨true,[.literal]⟩) (fun _ => Pulse.ref true)
    (fun i => ⟨rfl,rfl⟩)
  obtain ⟨g,t⟩ := h
  refine ⟨?_,t⟩
  ext i
  simp [full,bitmap,g,Pulse.mask_val,Pulse.tab_val]

def invoke {n : ℕ} {f : A → B} (p : Micro.Code K n f) (x : A) : Evaluation B :=
  let y := runMicro p x
  ⟨y.value,.jump :: y.events⟩

theorem invoke_exact {n : ℕ} {f : A → B} (p : Micro.Code K n f) (x : A) :
    Exact (invoke p x) (Pulse.eval p x) := by
  obtain ⟨g,t⟩ := micro_exact p x
  refine ⟨g,?_⟩
  simp [invoke,t,Pulse.eval,Nat.add_comm]

end
end FastLDMI.Movement
