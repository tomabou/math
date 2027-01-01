import FastLDMI.Audit.HalfAudit.Exact
import FastLDMI.Audit.HalfAudit.Search
import FastLDMI.Audit.StrictScalars.Alarm

/-! # The only division in the candidate keys is an exact half

In both the ordering keys and the tests, use a scalar operation specified
only on even nonnegative integers. The operation can have arbitrary
results and costs outside that set. The tournament still emits exactly
the old value and timing. No program tests parity or the flow invariant.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 350000
set_option maxRecDepth 2800

namespace FastLDMI.HalfAudit
open Gliding LDMI Sum Polar Arbor Motion Star Scan Gliding.Cruise Gliding.SpanRun Gliding.Transit
open Gliding.Patch Gliding.Foil Gliding.Total Gliding.Watch
open MM (Result)
open Arms.Dag (steps)
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {z : K → Bool}
    {h : ℤ → Result ℤ} {a : V → Star.Kind} {x : Store V K}
    {t : Finset V} {c : ℤ} {i j : V}

/-- The frame has one store per bound local, two operations for the branch,
and input and output access at the chosen instruction. -/
def weigh (h : ℤ → Result ℤ) (d : Axis V) (m : V → V) (a : V → Star.Kind)
    (q : V → ℤ) (i j : V) : Result ℤ :=
  let u := SafeRow.speed d m a j
  let x := Pulse.read q i
  let y := Pulse.read q j
  let p := Pulse.intAdd x.val y.val
  let half := Pulse.intEq u.value (-1)
  let v := if half.val then h p.val else ⟨p.val,1⟩
  let frame : List SafeRow.Act := [.store,.store,.store,.store,.store,
    .load,.branch,.load,.store]
  ⟨v.value,u.cost+x.time+y.time+p.time+half.time+frame.length+v.cost⟩

theorem weigh_exact (e : Exact h) (d : Axis V)
    (flow : Flow x.m a t x.q c) (w : (i,j) ∈ Alarm.grid x a) :
    weigh h d x.m a x.q i j = SafeRow.weigh d x.m a x.q i j := by
  rw [SafeRow.weigh_eq]
  simp only [weigh,SafeRow.speed_eq,Pulse.read,Pulse.intAdd,Pulse.intEq,
    decide_eq_true_eq,Alarm.weigh,Alarm.time]
  by_cases v : velocity x.m a j = -1
  · have k := Alarm.even flow w v
    rw [Alarm.time,if_pos v] at k
    rw [if_pos v,if_pos v,e.even (Alarm.mem.mp w).2.2 k]
    rfl
  rw [if_neg v,if_neg v]
  rfl

def compare (h : ℤ → Result ℤ) (z : K → Bool) (d : Axis V) (m : V → V) (q : V → ℤ)
    (a : V → Star.Kind) (f : V → K) (ρ : V → V → Result K) (r : V × V) : Result Bool :=
  let k := weigh h d m a q r.1 r.2
  let w := Alarm.Probe m q f k.value ρ r.1 r.2
  let u := Pulse.read m r.2
  let v := Pulse.read m r.1
  let eq := Pulse.equal d u.val v.val
  let zero := Audit.StrictScalars.zero z w.value
  let pair : List SafeRow.Act := [.first,.second]
  let grade : List SafeRow.Act := [.arg,.arg,.arg,.arg,.arg,.call,.store]
  let probe : List SafeRow.Act := [.arg,.arg,.arg,.arg,.arg,.arg,.arg,.call,.store]
  let saved : List SafeRow.Act := [.store,.store,.store,.store]
  let finish : List SafeRow.Act := [.load,.negate,.load,.negate,.conj,.store,.ret]
  let t := pair.length+grade.length+probe.length+u.time+v.time+eq.time+
    zero.cost+saved.length+finish.length
  ⟨(!eq.val) && (!zero.value),k.cost+w.cost+t⟩

theorem compare_exact (e : Exact h) (z : K → Bool) (d : Axis V)
    (flow : Flow x.m a t x.q c) (f : V → K) (ρ : V → V → Result K)
    (r : V × V) (w : r ∈ Alarm.grid x a) :
    compare h z d x.m x.q a f ρ r = SafeRow.compare z d x.m x.q a f ρ r := by
  rcases r with ⟨i,j⟩
  simp only [compare,SafeRow.compare,weigh_exact e d flow w]

def find (h : ℤ → Result ℤ) (z : K → Bool) (d : Axis V) (π : Plate V K) (a : V → Star.Kind)
    (f : V → K) (ρ : V → V → Result K) (u : ℤ) :=
  Tourney.search d (Alarm.selector π.m a true) (Alarm.selector π.m a false) π.q
    (weigh h d π.m a π.q) (compare h z d π.m π.q a f ρ) u

theorem find_exact (e : Exact h) (z : K → Bool) (d : Axis V)
    (flow : Flow x.m a t x.q c) (f : V → K) (ρ : V → V → Result K) (u : ℤ) :
    find h z d (plate x) a f ρ u = SafeRow.find z d (plate x) a f ρ u := by
  have l : Tourney.Chooses (Alarm.selector x.m a true) (Alarm.left x.m a) :=
    ⟨by simp [Alarm.left,Alarm.selector],fun _ => le_rfl⟩
  have r : Tourney.Chooses (Alarm.selector x.m a false) (Alarm.right x.m a) :=
    ⟨by simp [Alarm.right,Alarm.selector],fun _ => le_rfl⟩
  unfold find SafeRow.find
  refine search_local d x.q l r ?_ ?_ u
  · exact fun _ _ p => weigh_exact e d flow p
  exact compare_exact e z d flow f ρ

def schedule (h : ℤ → Result ℤ) (z : K → Bool) (d : Axis V) (π : Plate V K)
    (a : V → Star.Kind) (s : Trace (H V)) (ρ : V → V → Result K) (u : ℤ) :
    Result ((V → K) × ℤ) :=
  let f := SafeRow.write π a s ρ z d
  let cap := Alarm.cap π a u d.indices
  let y := find h z d π a f.value ρ cap.value
  ⟨(f.value,y.value),f.cost+cap.cost+y.cost+
    steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.write,.write]⟩

variable [DecidableEq K]

/-- A scalar zero test and any implementation of exact nonnegative halving
suffice on this execution, even if every key off the actual grid differs. -/
theorem schedule_exact (e : Exact h) (zero : ZeroOracle z) (d : Axis V)
    (flow : Flow x.m a t x.q c) (s : Trace (H V)) (ρ : V → V → Result K) (u : ℤ) :
    schedule h z d (plate x) a s ρ u = Alarm.schedule d (plate x) a s ρ u := by
  rw [← SafeRow.schedule_eq zero]
  simp only [schedule,SafeRow.schedule,find_exact e z d flow]

/-- The same entry condition as the paid scheduled motion supplies the
flow condition. -/
theorem schedule_open {P : Tier.Book V K} {Y : Tier.Bin V K} {R : V → Prop}
    {θ : ℤ} {L : Polar.Change V K} {s : Trace (H V)}
    (e : Exact h) (zero : ZeroOracle z) (d : Axis V)
    (p : Open P Y R t c θ x L a s) (ρ : V → V → Result K) (u : ℤ) :
    schedule h z d (plate x) a s ρ u = Alarm.schedule d (plate x) a s ρ u :=
  schedule_exact e zero d p.force.flow s ρ u

end
end FastLDMI.HalfAudit
