import FastLDMI.Audit.StrictScalars.Primitive
import FastLDMI.Window.Alarm.Stop

/-! The triangular solve uses three paid probes and the existing relay
quotient with an explicit zero alternative. The trace describes the two
signed delays, the selected coefficient, and the numerator as well. -/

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

inductive Register where
  | chart | trace | via | coord | paired | partner | weights | pivot
  | probe | input | left | right | numerator | answer | early | late

inductive Stroke (V : Type) where
  | load (r : Register)
  | write (r : Register)
  | read (r : Register) (i : V)
  | address (i : V)
  | storeTag | storePayload | split | jump | call | branch
  | subInt (a b : ℤ) | le (a b : ℤ) | zero | multiply | subtract

def anchor (s : Trace (H V)) (i : V) : Result V :=
  let t : List (Stroke V) :=
    [.load .trace,.load .via,.storeTag,.storePayload,.read .via i,.split,.branch]
  match s.via (inl i) with
  | none => ⟨i,(t ++ ([.load .coord,.write .pivot,.jump] : List (Stroke V))).length⟩
  | some (inl k) => ⟨k,(t ++ ([.split,.branch,.load .pivot] : List (Stroke V))).length⟩
  | some (inr _) => ⟨i,(t ++ ([.split,.branch,.load .coord] : List (Stroke V))).length⟩

theorem anchor_eq (s : Trace (H V)) (i : V) : anchor s i = ⟨Point.anchor s i,10⟩ := by
  unfold anchor Point.anchor
  cases s.via (inl i) with
  | none => rfl
  | some x => cases x <;> rfl

def mate (p : Plate V K) (i : V) : Result V :=
  let t : List (Stroke V) := [.load .chart,.load .paired,.address i,.read .paired i]
  ⟨p.m i,t.length⟩

def probeOps (i j : V) : List (Stroke V) :=
  [.load .probe,.address i,.address j,.call,.load .answer,.write .answer]

def delay (p : Plate V K) (i j : V) : Result ℤ :=
  let a := p.q i
  let b := p.q j
  let t : List (Stroke V) := [.load .chart,.load .weights,.address i,.read .weights i,
    .address j,.read .weights j,.subInt a b,.write .answer,.jump]
  ⟨a-b,t.length⟩

def coefficient (f : V → K) (k : V) (a b : ℤ) : Result K :=
  let t : List (Stroke V) := [.load .early,.load .late,.le a b,.branch]
  if a ≤ b then ⟨f k,(t ++ ([.load .input,.read .input k] : List (Stroke V))).length⟩
  else ⟨0,(t ++ ([.zero,.write .answer] : List (Stroke V))).length⟩

theorem coefficient_eq (f : V → K) (k : V) (a b : ℤ) :
    coefficient f k a b = ⟨if a ≤ b then f k else 0,6⟩ := by
  unfold coefficient
  split <;> rfl

def obtainRow (z : K → Bool) (π : Plate V K) (s : Trace (H V))
    (ρ : V → V → Result K) (f : V → K) (i : V) : Result K :=
  let a := anchor s i
  let k := a.value
  let u := mate π k
  let v := mate π i
  let p := ρ k i
  let q := ρ u.value i
  let r := ρ k v.value
  let first := delay π k u.value
  let last := delay π i v.value
  let c := coefficient f k first.value last.value
  let arithmetic : List (Stroke V) := [.load .right,.multiply,.load .left,.subtract]
  let numerator := p.value - c.value * q.value
  let result := Columns.divide z numerator r.value
  let localOps := a.cost + u.cost + v.cost + (probeOps k i).length +
    (probeOps u.value i).length + (probeOps k v.value).length + first.cost +
    last.cost + c.cost + arithmetic.length + result.cost
  ⟨result.value,p.cost + q.cost + r.cost + localOps⟩

theorem obtainRow_eq (h : ZeroOracle z) (π : Plate V K) (s : Trace (H V))
    (ρ : V → V → Result K) (f : V → K) (i : V) :
    obtainRow z π s ρ f i = Point.obtainRow π s ρ f i := by
  simp only [obtainRow,anchor_eq,coefficient_eq,Columns.divide_eq h,Point.obtainRow,
    Point.charged,Cruise.delay,delay,mate,probeOps,steps,List.length_cons,List.length_nil]

/-- Independent of the unconditional equality: under the existing
force and probe hypotheses the tested denominator is indeed nonzero. -/
theorem denominator {x : Store V K} {a : V → Star.Kind} {s : Trace (H V)}
    {t : Finset V} {c : ℤ} {ρ : V → V → Result K} {κ : ℕ}
    (h : InForce x a t c s) (e : Motor.Probes ρ x.B κ)
    {i : V} (w : Point.due x.m x.q a i) :
    (ρ (anchor s i).value (x.m i)).value ≠ 0 := by
  rw [anchor_eq, (e (Point.anchor s i) (x.m i)).1]
  exact (Point.identify h w).nonzero

end
end FastLDMI.Gliding.SafeRow
