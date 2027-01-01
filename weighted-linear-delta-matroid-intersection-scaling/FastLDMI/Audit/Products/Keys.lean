import FastLDMI.Audit.Peak.Load
import FastLDMI.Blocking.Pipe.Tier.LiteSensorDoor
import FastLDMI.Blocking.Pipe.Tier.LiteOpening

/-!
# In-line key comparisons and the front pair of page copies

The common four-action allowance for a key is for in-line access to the
fields already in scope. In particular no directory search is invoked.
The two page copies work with arbitrary old contents. Only the indices
in the installed page list are written.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.DirectKeys
open LDMI Micro Arms.Dag Spool Control PeakAudit FastLDMI.Steps
open MM (Result)
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
  [Fintype I] [Fintype X] {d : Arms.Dag.Order X} {q : Room d}

def read (t : Directory X) (a : X) : Evaluation X :=
  let b := t.base a
  let present := decide (a ∈ t.written)
  ⟨if present then t.values a else t.remap b,[.fetch,.fetch,.branch,.fetch]⟩

omit [Fintype X] in
theorem read_ok (t : Directory X) (a : X) :
    (read t a).Emits (t.key a) directKey :=
  ⟨by simp [read,Directory.key],rfl⟩

def same (t : Directory X) (a b : X) : Evaluation Bool :=
  let i := read t a
  let j := read t b
  ⟨decide (i.value = j.value),i.events ++ j.events ++ [.compare,.branch]⟩

omit [Fintype X] in
theorem same_ok (t : Directory X) (a b : X) :
    (same t a b).Emits (decide (t.key a = t.key b)) (2*directKey+2*test1) :=
  ⟨by simp only [same,(read_ok t a).1,(read_ok t b).1],rfl⟩

open Flow

/-! The first comparison is the one in Parcel.choose. Both proxy
queries remain separately charged. -/
def opening (c : Machine I X) (u : Locker q I K) (p : Duty I X K)
    (cold : X → Option I) : Result (Parcel q I K) :=
  let a := p.scene.left
  let b := p.scene.right c
  let ap := u.proxy a
  let bp := u.proxy b
  let test := same u.names.table a b
  let y :=
    if test.value then
      Parcel.mk (.swallow p 0 ∅) u cold [] [.beginAt a b .same] pause
    else if bp.value = none then
      if ap.value = none then Parcel.mk (.read p) u cold [] [.beginAt a b .clear] pause
      else Parcel.route c u p cold b a bp.value ap.value
    else Parcel.route c u p cold a b ap.value bp.value
  ⟨y,localOps 25 10 6+test.events.length+2*callWith 2+ap.cost+bp.cost+
    3*formNode 4+formNode 8+2*push1⟩

omit [Field K] [DecidableEq K] [Fintype I] [Fintype X] in
theorem opening_ok (c : Machine I X) (u : Locker q I K) (p : Duty I X K)
    (cold : X → Option I) : opening c u p cold = Parcel.choose c u p cold := by
  simp only [opening,(same_ok _ _ _).1,(same_ok _ _ _).2,decide_eq_true_eq,Parcel.choose]
  rfl

/-- Observation of the page. It identifies every unlisted address
with the implicit zero of a sparse view. -/
def view (H : Finset I) (r : Page I K) (i : I) := if i ∈ H then r.data i else 0

variable (o : Arms.Dag.Order I) (H : Finset I) (c : I → I) (z : Registry q)
  (j : Packet I X K) (x y : Input I K) (r t : I → K)

omit [Fintype X] in
theorem page_ok :
    let a := PeakAudit.materialize x r (entries o H)
    let b := Page.load (entries o H) x.row
    view H a.value = b.value.data ∧ a.events.length ≤ b.cost := by
  obtain ⟨e,_,h⟩ := sensor_copy x r o H
  refine ⟨?_,h⟩
  funext i
  simp only [view,e,Page.load,entries_set]
  split <;> rfl

def front : Result (Output I (Shipment I X K) (Sensor q I K)) :=
  let test := same z.table j.a j.b
  let fee := localOps 8 0 4 + test.events.length + Sensor.sendTime
  if test.value then
    ⟨some (Sensor.alert c (.item j false),⟨c,z,.idle⟩),fee⟩
  else
    let a := z.combine j.a j.b
    let p := PeakAudit.materialize x r (entries o H)
    let w := PeakAudit.materialize y t (entries o H)
    ⟨some (Sensor.alert c (.item j true),⟨c,a.value,.root (view H p.value) (view H w.value)⟩),
      fee+callWith 3+a.cost+2*callWith 2+p.events.length+w.events.length+localOps 5 0 4⟩

theorem front_ok (hx : x.row = j.x) (hy : y.row = j.y) :
    let a := front o H c z j x y r t
    let b := Sensor.notify o H c z j
    a.value = b.value ∧ a.cost ≤ b.cost := by
  obtain ⟨u,f⟩ := page_ok o H x r
  obtain ⟨v,g⟩ := page_ok o H y t
  rw [hx] at u f
  rw [hy] at v g
  have fee : localOps 8 0 4 + (2*directKey+2*test1) = localOps 8 2 4+2*directKey := rfl
  simp only [front,(same_ok _ _ _).1,(same_ok _ _ _).2,decide_eq_true_eq,
    Sensor.notify,Registry.key,u,v,fee]
  split
  · exact ⟨rfl,le_rfl⟩
  refine ⟨rfl,?_⟩
  simp only
  omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.DirectKeys
