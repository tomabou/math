import FastLDMI.Audit.Harvest.Scalar
import FastLDMI.Pulse.Matrix
import FastLDMI.Execution.Steps.Micro

namespace FastLDMI.Audit.HarvestTrace
open LDMI Steps
noncomputable section

variable {I J K A B : Type}

def read (x : I → A) (i : I) : Replay (Pulse.read x i) :=
  ⟨⟨x i,[.load,.load,.fetch]⟩,rfl,rfl⟩

def bit [DecidableEq I] (s : Finset I) (i : I) : Replay (Pulse.bit s i) :=
  ⟨⟨decide (i ∈ s),[.load,.load,.fetch]⟩,rfl,rfl⟩

def put [DecidableEq I] (x : I → A) (i : I) (a : A) : Replay (Pulse.put x i a) :=
  ⟨⟨Function.update x i a,[.load,.load,.load,.store]⟩,rfl,rfl⟩

def cell (x : Matrix I J K) (i : I) (j : J) : Replay (Pulse.cell x i j) :=
  link (read x i) fun r => read r j

/-- The loop visits the axis. Each return is deposited in an initially
vacant slot. `Evaluation.array_exact` also proves the store is total. -/
def tab (d : Axis I) {p : I → Pulse A} (f : ∀ i, Replay (p i)) : Replay (Pulse.tab d p) :=
  ⟨Evaluation.array d (fun i => (f i).act),
    Evaluation.array_exact (g:=fun i => (p i).val) (c:=fun i => (p i).time)
      d (fun i => (f i).ok)⟩

/-- A mask denotes the bitmap just written, not a list of matching keys. -/
def mask [DecidableEq I] (d : Axis I) {p : I → Pulse Bool} (f : ∀ i, Replay (p i)) :
    Replay (Pulse.mask d p) := by
  have b := Evaluation.array_exact (p:=fun i => (f i).act) (g:=fun i => (p i).val)
    (c:=fun i => (p i).time) d (fun i => (f i).ok)
  refine ⟨Evaluation.bitmap d (fun i => (f i).act),?_,b.2⟩
  ext i
  simp [Evaluation.bitmap,b.1,Pulse.mask]

def micro [Field K] [DecidableEq K] {n : ℕ} {f : A → B} (p : Micro.Code K n f)
    (x : A) : Replay (Pulse.eval p x) :=
  let q := runMicro p x
  ⟨⟨q.value,.jump :: q.events⟩,(micro_exact p x).1,
    by simp [q,(micro_exact p x).2,Pulse.eval,Nat.add_comm]⟩

end
end FastLDMI.Audit.HarvestTrace
