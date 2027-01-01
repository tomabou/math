import FastLDMI.Gate.View.Issue

/-! # Partial execution of the concrete view program

The scalar and matrix subprograms are reused verbatim. The only source
of partiality in this program is the desk relation in `issue`.
The projection `form_old` checks the full program by definitional equality.
-/
open Matrix Finset LDMI Sum
namespace FastLDMI.Gate.View
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small Pulse Redo Platter
open Platter.Concrete (Settings)
open Flow (atom)
noncomputable section
set_option synthInstance.maxSize 2300
set_option maxRecDepth 4000
set_option maxHeartbeats 380000
set_option linter.unusedSectionVars false
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K] {b : ℕ}

def service (d : Settings V K) (π : V ≃ Fin d.axis.len) (mate : V → V)
    (X : Store V K) (z : V → Spoke.Cell V K) (h : V)
    (e : Fin b → V) (idx : V → Fin b) (y : Platter.State V K) : Flow (Platter.State V K) := do
  let u ← issue d mate X e idx h
  let z₀ ← atom (Pulse.read z h)
  let q ← atom (ref X.q)
  let A ← atom (ref y.table)
  let B ← atom (ref u.vector)
  let C ← atom (Platter.Concrete.repair d.axis π d.q d.menu d.N e q z₀ A B)
  atom (commit y e idx h u C)

def start (d : Settings V K) (π : V ≃ Fin d.axis.len) (mate : V → V)
    (X : Store V K) (z : V → Spoke.Cell V K) (h : V)
    (l : List V) (b : Fin l.length) (y : Platter.State V K) : Flow (Platter.State V K) := do
  let e ← atom (vector l)
  let idx ← atom (Slate.index d.axis (slots l.length) e b)
  service d π mate X z h e idx y

def attempt (d : Settings V K) (π : V ≃ Fin d.axis.len) (mate : V → V)
    (X : Store V K) (z : V → Spoke.Cell V K) (h : V) (l : List V) (y : Platter.State V K) :=
  Flow.inspect l (fun _ => atom (ref y))
    (fun i t => start d π mate X z h (i::t) ⟨0,Nat.succ_pos _⟩ y)

def step (d : Settings V K) (π : V ≃ Fin d.axis.len) (mate : V → V)
    (X : Store V K) (z : V → Spoke.Cell V K) (H : Finset V) (h : V) (y : Platter.State V K) :
    Flow (Platter.State V K) := do
  let b ← atom (bit H h)
  let i ← atom (Pulse.read mate h)
  let u ← atom (equal d.axis i h)
  let skip ← atom (either b u)
  Flow.test skip (fun _ => atom (ref y)) fun _ => do
    let m ← atom (ref X.m)
    let l ← atom (Platter.collect d.axis m h)
    attempt d π mate X z h l y

def cycle (d : Settings V K) (π : V ≃ Fin d.axis.len) (mate : V → V)
    (X : Store V K) (z : V → Spoke.Cell V K) (H : Finset V) (l : List V) (y : Platter.State V K) :=
  Flow.roll l y (step d π mate X z H)

def form (d : Settings V K) (mate : V → V) (X : Store V K)
    (A : Matrix V V K) (z : V → Spoke.Cell V K) (g : ℕ) : Flow (Platter.View V K) := do
  let m ← atom (ref X.m)
  let C ← atom (Pulse.mask d.axis fun _ => ref true)
  let l ← atom (Slate.children d.axis C m)
  let H ← atom (Platter.Concrete.labels d g m)
  let i ← atom (OrderTape.arrays d.axis d.axis.indices (.refl _))
  let y ← atom (seed d.axis m A z)
  let u ← cycle d i mate X z H l y
  atom (showView m C H u)

theorem form_old (d : Settings V K) (mate : V → V) (X : Store V K)
    (A : Matrix V V K) (z : V → Spoke.Cell V K) (g : ℕ) :
    (form d mate X A z g).old = Platter.Concrete.form d mate X A z g := rfl

def Safe (d : Settings V K) (mate : V → V) (X : Store V K)
    (A : Matrix V V K) (z : V → Spoke.Cell V K) (g : ℕ) : Prop :=
  (form d mate X A z g).Live

variable {d : Settings V K} {mate : V → V} {X : Store V K}
    {A : Matrix V V K} {z : V → Spoke.Cell V K} {g : ℕ}

theorem form_run (s : Safe d mate X A z g) :
    let p := Platter.Concrete.form d mate X A z g
    (form d mate X A z g).run p.val p.time :=
  Flow.Live.actual s

theorem form_iff (s : Safe d mate X A z g) (v : Platter.View V K) (t : ℕ) :
    (form d mate X A z g).run v t ↔
      (Platter.Concrete.form d mate X A z g).val = v ∧
      (Platter.Concrete.form d mate X A z g).time = t := by
  constructor
  · exact fun h => (form d mate X A z g).agrees h
  · rintro ⟨rfl,rfl⟩
    exact form_run s

end
end FastLDMI.Gate.View
