import FastLDMI.Gate.Traces.Roll

/-! # The full view program with chronological emissions -/
open Matrix LDMI
namespace FastLDMI.Gate.Traces
open Global Global.Finder Polar Bundle Arms Arbor Small Redo
open Platter.Concrete (Settings)
open Gate.View (Flow)
noncomputable section
set_option synthInstance.maxSize 2400
set_option maxRecDepth 3600
set_option maxHeartbeats 380000
set_option linter.unusedSectionVars false

variable {V K A B : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {d : Settings V K}

variable {b : ℕ}

def service (d : Settings V K) (π : V ≃ Fin d.axis.len) (mate : V → V)
    (X : Store V K) (z : V → Spoke.Cell V K) (h : V)
    (e : Fin b → V) (idx : V → Fin b) (y : Platter.State V K) : Code d (Platter.State V K) := do
  let u ← Code.issue d mate X e idx h
  let z₀ ← Code.op d (.read z h)
  let q ← Code.op d (.load X.q)
  let A ← Code.op d (.load y.table)
  let B ← Code.op d (.load u.vector)
  let C ← Code.op d (.repair π e q z₀ A B)
  Code.op d (.commit y e idx h u C)

def start (d : Settings V K) (π : V ≃ Fin d.axis.len) (mate : V → V)
    (X : Store V K) (z : V → Spoke.Cell V K) (h : V)
    (l : List V) (b : Fin l.length) (y : Platter.State V K) : Code d (Platter.State V K) := do
  let e ← Code.op d (.vector l)
  let idx ← Code.op d (.index e b)
  service d π mate X z h e idx y

def attempt (d : Settings V K) (π : V ≃ Fin d.axis.len) (mate : V → V)
    (X : Store V K) (z : V → Spoke.Cell V K) (h : V) (l : List V) (y : Platter.State V K) :=
  Code.inspect l (fun _ => Code.op d (.load y))
    (fun i t => start d π mate X z h (i::t) ⟨0,Nat.succ_pos _⟩ y)

def step (d : Settings V K) (π : V ≃ Fin d.axis.len) (mate : V → V)
    (X : Store V K) (z : V → Spoke.Cell V K) (H : Finset V) (h : V) (y : Platter.State V K) :
    Code d (Platter.State V K) := do
  let b ← Code.op d (.bit H h)
  let i ← Code.op d (.read mate h)
  let u ← Code.op d (.equal i h)
  let skip ← Code.op d (.either b u)
  Code.test skip (fun _ => Code.op d (.load y)) fun _ => do
    let m ← Code.op d (.load X.m)
    let l ← Code.op d (.collect m h)
    attempt d π mate X z h l y

def cycle (d : Settings V K) (π : V ≃ Fin d.axis.len) (mate : V → V)
    (X : Store V K) (z : V → Spoke.Cell V K) (H : Finset V) (l : List V)
    (y : Platter.State V K) :=
  Code.roll l y (step d π mate X z H)

def form (d : Settings V K) (mate : V → V) (X : Store V K)
    (M : Matrix V V K) (z : V → Spoke.Cell V K) (g : ℕ) : Code d (Platter.View V K) := do
  let m ← Code.op d (.load X.m)
  let C ← Code.op d .mask
  let l ← Code.op d (.children C m)
  let H ← Code.op d (.labels g m)
  let i ← Code.op d (.arrays d.axis)
  let y ← Code.op d (.seed m M z)
  let u ← cycle d i mate X z H l y
  Code.op d (.showView m C H u)

/-- All computations, operands, control and default-free call premises
coincide with the original partial execution. -/
theorem form_flow (d : Settings V K) (mate : V → V) (X : Store V K)
    (M : Matrix V V K) (z : V → Spoke.Cell V K) (g : ℕ) :
    (form d mate X M z g).flow = Gate.View.form d mate X M z g := rfl

def Runs (d : Settings V K) (mate : V → V) (X : Store V K)
    (M : Matrix V V K) (z : V → Spoke.Cell V K) (g : ℕ) :=
  (form d mate X M z g).emits

end
end FastLDMI.Gate.Traces
