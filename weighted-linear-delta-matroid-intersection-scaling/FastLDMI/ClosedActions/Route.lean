import FastLDMI.ClosedCapsule.Motion
import FastLDMI.Window.Flight.Travel

/-! One flight segment yields a saved packet with its own batch width. The movement amount remains a natural number. -/

namespace FastLDMI.ClosedActions
open LDMI Gliding Arbor ClosedCapsule
open scoped Matrix
noncomputable section

variable {V T I W K : Type}
variable [DecidableEq V] [Field K] {b : ℕ}
variable [DecidableEq K]

abbrev Segment (V K : Type) := ℕ × Store V K × Program V K
abbrev Stage (V K : Type) := ℕ × Store V K × Saved V K

def reveal (v : Axis V) (β : MM.Bank) (h : 0 < b) (z : Segment V K) :
    Flight.Output V K :=
  (z.1,z.2.1,denote v β h z.2.2)

def exhibit (v : Axis V) (β : MM.Bank) (z : Stage V K) : Flight.Output V K :=
  (z.1,z.2.1,saved v β z.2.2)

def batch (v : Axis V) (u : Axis (Polar.H V)) (β : MM.Bank) (h : 0 < b)
    (mate : V → V) (owner : V → Option V) (F t : Finset V)
    (c : ℤ) (d : ℕ) (x : Store V K) : MM.Result (Segment V K) :=
  let a := direction v β h owner F d x
  let y := shortRun v u β h mate t c d a.value.tree a.value.raw a.value.order
  let z := direction v β h owner F y.value.1 y.value.2.1
  let p := assemble a.value.code y.value.2.2 z.value.code
  ⟨(y.value.1,z.value.tree,p.value),a.cost+y.cost+(z.cost+(23+p.events.length))+50⟩

theorem batch_eq (v : Axis V) (u : Axis (Polar.H V)) (β : MM.Bank) (h : 0 < b)
    (mate : V → V) (owner : V → Option V) (F t : Finset V)
    (c : ℤ) (d : ℕ) (x : Store V K) :
    interpret (reveal v β h) (batch v u β h mate owner F t c d x) =
      Flight.batch v u β h mate owner F t c d x := by
  rw [Flight.batch,← direction_eq,Flight.clip,← direction_eq]
  rfl

def bySize (v : Axis V) (β : MM.Bank) (mate : V → V) (owner : V → Option V)
    (F t : Finset V) (c : ℤ) (d : ℕ) (x : Store V K) : MM.Result (Stage V K) :=
  let w := Flight.lookup d d
  let z := batch v (v.sum v) β (Nat.succ_pos w.value) mate owner F t c d x
  let s := storeWidth (Nat.succ_pos w.value) z.value.2.2
  ⟨(z.value.1,z.value.2.1,s.value),w.cost+z.cost+(15+s.events.length)⟩

theorem bySize_eq (v : Axis V) (β : MM.Bank) (mate : V → V) (owner : V → Option V)
    (F t : Finset V) (c : ℤ) (d : ℕ) (x : Store V K) :
    interpret (exhibit v β) (bySize v β mate owner F t c d x) =
      Flight.bySize v β mate owner F t c d x := by
  rw [Flight.bySize,← batch_eq]
  rfl

theorem width_eq (v : Axis V) (β : MM.Bank) (mate : V → V) (owner : V → Option V)
    (F t : Finset V) (c : ℤ) (d : ℕ) (x : Store V K) :
    (bySize v β mate owner F t c d x).value.2.2.width =
      min d d.sqrt + 1 := by
  change (Flight.lookup d d).value + 1 = _
  rw [(Flight.lookup_ok _ _).1]

end
end FastLDMI.ClosedActions

/-! A nonempty sequence of segment programs, with no procedure or time stored in a link. Applying the route passes the returned matrix forward. -/

namespace FastLDMI.ClosedActions
open LDMI Gliding Arbor ClosedCapsule
open scoped Matrix
noncomputable section

variable {V T I W K : Type}
variable [DecidableEq V] [Field K] {b : ℕ}

inductive Route (V K : Type) where
  | one (a : Saved V K)
  | more (a : Saved V K) (t : Route V K)

def Route.joins : Route V K → ℕ
  | .one _ => 0
  | .more _ t => t.joins + 1

def route (v : Axis V) (β : MM.Bank) : Route V K → Session.Capsule V K
  | .one a => saved v β a
  | .more a t => Layering.combine (saved v β a) (route v β t)

def applySegment (v : Axis V) (β : MM.Bank) (p : Saved V K) (X : Square V K) :=
  compute v β p.pos p.body X

def execute (v : Axis V) (β : MM.Bank) (X : Square V K) :
    Route V K → MM.Result (Square V K)
  | .one a => applySegment v β a X
  | .more a t =>
    let y := applySegment v β a X
    let z := execute v β y.value t
    ⟨z.value,5+y.cost+z.cost⟩

theorem execute_eq (v : Axis V) (β : MM.Bank) (X : Square V K) (r : Route V K) :
    execute v β X r = paid (route v β r X) := by
  induction r generalizing X with
  | one a => exact compute_eq ..
  | more a t ih =>
    rw [execute,route,ih]
    simp only [applySegment,compute_eq,paid,saved,combine_time,combine_value]

def visited (v : Axis V) (β : MM.Bank) (X : Square V K) :
    Route V K → List (Saved V K × Square V K)
  | .one a => [(a,X)]
  | .more a t => (a,X)::visited v β (applySegment v β a X).value t

def charges (v : Axis V) (β : MM.Bank) (l : List (Saved V K × Square V K)) :=
  (l.map (fun x => (applySegment v β x.1 x.2).cost)).sum

theorem execute_cost (v : Axis V) (β : MM.Bank) (X : Square V K) (r : Route V K) :
    (execute v β X r).cost = charges v β (visited v β X r) + 5*r.joins := by
  induction r generalizing X with
  | one => rfl
  | more a t ih =>
    simp only [execute,visited,Route.joins,ih,charges,List.map_cons,List.sum_cons]
    omega

theorem visited_length (v : Axis V) (β : MM.Bank) (X : Square V K) (r : Route V K) :
    (visited v β X r).length = r.joins + 1 := by
  induction r generalizing X with
  | one => rfl
  | more a t ih => simp only [visited,List.length_cons,ih,Route.joins]

end
end FastLDMI.ClosedActions
