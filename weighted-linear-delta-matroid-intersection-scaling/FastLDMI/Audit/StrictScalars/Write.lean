import FastLDMI.Audit.StrictScalars.Point
import FastLDMI.PriceOrder
import FastLDMI.Pulse.Scalar

/-! Pass the new scalar equation through the actual row updates,
including sorting and the initial rank and zero arrays. -/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option maxRecDepth 2800

namespace FastLDMI.Gliding.SafeRow
open LDMI Sum Polar Arbor Motion Star Scan Cruise SpanRun Transit
open Patch Foil Total Watch
open MM (Result)
open Arms.Dag (steps)
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {z : K → Bool}

variable (π : Plate V K) (a : V → Star.Kind) (s : Trace (H V))
    (ρ : V → V → Result K)

def append (z : K → Bool) (f : V → K) (i : V) : Result (V → K) :=
  let w := if Point.due π.m π.q a i then obtainRow z π s ρ f i else ⟨0,steps [.read]⟩
  let r := Pulse.put f i w.value
  ⟨r.val,w.cost + (steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.jump,.jump,
    .read,.read,.read,.read,.read,.read,.read,.read,.jump,.jump,
    .read,.read,.read,.read,.read,.read] + r.time)⟩

theorem append_eq (h : ZeroOracle z) (f : V → K) (i : V) :
    append π a s ρ z f i = Point.append π a s ρ f i := by
  simp only [append,obtainRow_eq h]
  rfl

def triangular (z : K → Bool) : List V → (V → K) → Result (V → K)
  | [],f => ⟨f,steps [.read,.jump,.read,.write]⟩
  | i::l,f =>
    let y := append π a s ρ z f i
    let r := triangular z l y.value
    ⟨r.value,y.cost+r.cost+steps [
      .read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.write]⟩

theorem triangular_eq (h : ZeroOracle z) (l : List V) (f : V → K) :
    triangular π a s ρ z l f = Point.triangular π a s ρ l f := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih => simp only [triangular,Point.triangular,append_eq π a s ρ h,ih]

def rank (i : V) : Result ℤ :=
  let t := Pulse.read s.stamp (inl i)
  let n := Pulse.scalar .ofNat t.val
  let frame : List (Stroke V) := [.storeTag,.storePayload,.write .input,.write .answer]
  ⟨n.val,t.time + n.time + frame.length⟩

theorem rank_eq (i : V) : rank s i = ⟨Point.rank s i,10⟩ := rfl

def write (z : K → Bool) (v : Axis V) : Result (V → K) :=
  let r := Spool.fill v (rank s)
  let y := (PriceOrder.run r.value v.indices).result
  let g := Spool.fill v fun _ => ⟨(0:K),steps [.read,.write]⟩
  let p := triangular π a s ρ z y.value g.value
  ⟨p.value,r.cost+y.cost+g.cost+p.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.write]⟩

theorem write_eq (h : ZeroOracle z) (v : Axis V) :
    write π a s ρ z v = Point.write v π a s ρ := by
  have e : rank s = fun i => ⟨Point.rank s i,10⟩ := funext (rank_eq s)
  have b (q : V → ℤ) (l : List V) : (PriceOrder.run q l).result = Gliding.sort q l :=
    (PriceOrder.paid q l).1
  simp only [write,b,triangular_eq π a s ρ h,e]
  rfl


end
end FastLDMI.Gliding.SafeRow
