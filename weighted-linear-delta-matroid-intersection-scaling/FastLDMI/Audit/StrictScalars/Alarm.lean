import FastLDMI.Audit.StrictScalars.Write

/-! Scalar dual arithmetic and tests in the alarm caller. The integer
division is by two, on the calculated sum of two individual prices. -/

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


inductive Act where
  | load | arg | store | tag | branch | choose | first | second | call | ret | negate | conj

def speed (d : Axis V) (m : V → V) (a : V → Star.Kind) (i : V) : Result ℤ :=
  let k := Pulse.read a i
  let r := Pulse.read m i
  let b := Pulse.equal d r.val i
  let u : ℤ := match k.val with
    | .pin => if b.val then -1 else 1
    | .off => 0
    | .full => if b.val then 1 else -1
  let frame : List Act := [.store,.store,.store,.load,.tag,.branch,.choose,.store,.ret]
  ⟨u,k.time+r.time+b.time+frame.length⟩

theorem speed_eq (d : Axis V) (m : V → V) (a : V → Star.Kind) (i : V) :
    speed d m a i = ⟨velocity m a i,18⟩ := by
  simp only [speed,Pulse.read,Pulse.equal,decide_eq_true_eq,velocity]
  cases a i <;> rfl

def weigh (d : Axis V) (m : V → V) (a : V → Star.Kind) (q : V → ℤ) (i j : V) : Result ℤ :=
  let u := speed d m a j
  let x := Pulse.read q i
  let y := Pulse.read q j
  let p := Pulse.intAdd x.val y.val
  let half := Pulse.intEq u.value (-1)
  let v := Pulse.test half.val
    (fun _ => Pulse.scalar .halve p.val)
    (fun _ => do let n ← Pulse.ref p.val; Pulse.ref n)
  let saved : List Act := [.store,.store,.store,.store,.store]
  ⟨v.val,u.cost+x.time+y.time+p.time+half.time+saved.length+v.time⟩

theorem weigh_eq (d : Axis V) (m : V → V) (a : V → Star.Kind) (q : V → ℤ) (i j : V) :
    weigh d m a q i j = Alarm.weigh m a q i j := by
  simp only [weigh,speed_eq,Pulse.read,Pulse.intAdd,Pulse.intEq,Pulse.test_val,
    Pulse.test_time,decide_eq_true_eq,Alarm.weigh,Alarm.time]
  split <;> rfl

/-- No rounding occurs when halving a time in the live grid. -/
theorem exact_half {m : V → V} {a : V → Star.Kind} {q : V → ℤ} {s : Finset V}
    {c : ℤ} (flow : Flow m a s q c) {i j : V}
    (neg : velocity m a i = -1) (h : velocity m a j = -1) (d : Axis V) :
    2*(weigh d m a q i j).value = q i + q j := by
  have active (x : V) (e : velocity m a x = -1) : a x ≠ .off := by
    intro w
    simp [velocity,w] at e
  have p := flow.live (active i neg)
  have r := flow.live (active j h)
  simp only [weigh_eq,Alarm.weigh,Alarm.time,if_pos h]
  omega

def compare (z : K → Bool) (d : Axis V) (m : V → V) (q : V → ℤ)
    (a : V → Star.Kind) (f : V → K) (ρ : V → V → Result K) (r : V × V) : Result Bool :=
  let k := weigh d m a q r.1 r.2
  let w := Alarm.Probe m q f k.value ρ r.1 r.2
  let u := Pulse.read m r.2
  let v := Pulse.read m r.1
  let eq := Pulse.equal d u.val v.val
  let zero := Audit.StrictScalars.zero z w.value
  let pair : List Act := [.first,.second]
  let grade : List Act := [.arg,.arg,.arg,.arg,.arg,.call,.store]
  let probe : List Act := [.arg,.arg,.arg,.arg,.arg,.arg,.arg,.call,.store]
  let saved : List Act := [.store,.store,.store,.store]
  let finish : List Act := [.load,.negate,.load,.negate,.conj,.store,.ret]
  let t := pair.length+grade.length+probe.length+u.time+v.time+eq.time+
    zero.cost+saved.length+finish.length
  ⟨(!eq.val) && (!zero.value),k.cost+w.cost+t⟩

variable [DecidableEq K]

theorem compare_eq (h : ZeroOracle z) (d : Axis V) (m : V → V) (q : V → ℤ)
    (a : V → Star.Kind) (f : V → K) (ρ : V → V → Result K) (r : V × V) :
    compare z d m q a f ρ r = Alarm.test m q a f ρ r := by
  have combine (i j : V) (x : K) :
      (!decide (i = j) && !decide (x = 0)) = decide (i ≠ j ∧ x ≠ 0) := by
    exact Bool.eq_iff_iff.mpr (by simp)
  simp only [compare,weigh_eq,Audit.StrictScalars.zero_ok h,Audit.StrictScalars.observe,
    Pulse.read,Pulse.equal,Pulse.fzero,combine]
  rfl

def find (z : K → Bool) (d : Axis V) (π : Plate V K) (a : V → Star.Kind)
    (f : V → K) (ρ : V → V → Result K) (u : ℤ) :=
  Tourney.search d (Alarm.selector π.m a true) (Alarm.selector π.m a false) π.q
    (weigh d π.m a π.q) (compare z d π.m π.q a f ρ) u

theorem find_eq (h : ZeroOracle z) (d : Axis V) (π : Plate V K) (a : V → Star.Kind)
    (f : V → K) (ρ : V → V → Result K) (u : ℤ) :
    find z d π a f ρ u = Alarm.find d π a f ρ u := by
  have e : weigh d π.m a π.q = Alarm.weigh π.m a π.q :=
    funext fun i => funext (weigh_eq d π.m a π.q i)
  have b : compare z d π.m π.q a f ρ = Alarm.test π.m π.q a f ρ :=
    funext (compare_eq h d π.m π.q a f ρ)
  rw [find,e,b]
  rfl

def schedule (z : K → Bool) (d : Axis V) (π : Plate V K) (a : V → Star.Kind)
    (s : Trace (H V)) (ρ : V → V → Result K) (u : ℤ) : Result ((V → K) × ℤ) :=
  let f := write π a s ρ z d
  let h := Alarm.cap π a u d.indices
  let y := find z d π a f.value ρ h.value
  ⟨(f.value,y.value),f.cost+h.cost+y.cost+
    steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.write,.write]⟩

theorem schedule_eq (h : ZeroOracle z) (d : Axis V) (π : Plate V K) (a : V → Star.Kind)
    (s : Trace (H V)) (ρ : V → V → Result K) (u : ℤ) :
    schedule z d π a s ρ u = Alarm.schedule d π a s ρ u := by
  simp only [schedule,write_eq π a s ρ h,find_eq h]
  rfl

end
end FastLDMI.Gliding.SafeRow
