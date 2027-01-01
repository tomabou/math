import FastLDMI.Window.Convoy.Advance
import FastLDMI.Execution.Steps.Events

/-! A packet retains a fixed layout of references and one optional batch per orientation. A slot is a site, mask, row and direction bit. No field holds a matrix operation or a clock. -/

namespace FastLDMI.ClosedCapsule
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open Gliding.Queue
open scoped Matrix
noncomputable section

variable {V T I K W : Type}
variable [DecidableEq V] [Field K] {v : Axis V} {β : MM.Bank} {b : ℕ}

abbrev Tape (V K : Type) := Session.Tape V K

inductive Lead (V K : Type)
  | pass
  | replay (z : Tape V K)

structure Orient (V K : Type) where
  first : Lead V K
  second : Tape V K

structure Middle (V K : Type) where
  layers : Tape V K
  group : V → V
  rate : V → K

structure Program (V K : Type) where
  enter : Orient V K
  core : Middle V K
  leave : Orient V K

structure Saved (V K : Type) where
  width : ℕ
  pos : 0 < width
  body : Program V K

/-- The following maps specify how the fields are observed in the original
function-typed interface. Actual execution below uses the fields directly. -/
def lead (v : Axis V) (β : MM.Bank) (h : 0 < b) : Lead V K → Session.Capsule V K
  | .pass => Pulse.ref
  | .replay z => Session.action v β h z

def orient (v : Axis V) (β : MM.Bank) (h : 0 < b) (a : Orient V K) :
    Session.Capsule V K :=
  Layering.combine (lead v β h a.first) (Session.action v β h a.second)

def middle (v : Axis V) (β : MM.Bank) (h : 0 < b) (a : Middle V K) :
    Session.Capsule V K :=
  Carry.issue v (Carry.pending a.group a.rate) (Session.action v β h a.layers)

def denote (v : Axis V) (β : MM.Bank) (h : 0 < b) (a : Program V K) :
    Session.Capsule V K :=
  Layering.combine (Layering.combine (orient v β h a.enter) (middle v β h a.core))
    (orient v β h a.leave)

def saved (v : Axis V) (β : MM.Bank) (a : Saved V K) : Session.Capsule V K :=
  denote v β a.pos a.body

end
end FastLDMI.ClosedCapsule

/-! Only two matrix subroutines occur when applying a saved program. Their clocks are recovered from the actual operands in the execution trace. -/

namespace FastLDMI.ClosedCapsule
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open Gliding.Queue
open scoped Matrix
noncomputable section

variable {V T I K W : Type}
variable [DecidableEq V] [Field K] {v : Axis V} {β : MM.Bank} {b : ℕ}

abbrev Square (V K : Type) := Matrix V V K

inductive Command (V K : Type)
  | step (e : Steps.Event)
  | batch (items : List (Slot V K)) (X : Square V K)
  | applyRates (m : V → V) (f : V → K) (X : Square V K)

structure Trace (V K : Type) where
  value : Square V K
  commands : List (Command V K)

def charge (v : Axis V) (β : MM.Bank) (h : 0 < b) : Command V K → ℕ
  | .step _ => 1
  | .batch items X => (Queue.execute v β h false items X).cost
  | .applyRates m f X => (Carry.right v (Carry.pending m f) X).time

def time (v : Axis V) (β : MM.Bank) (h : 0 < b) (l : List (Command V K)) : ℕ :=
  (l.map (charge v β h)).sum

def readout (v : Axis V) (β : MM.Bank) (h : 0 < b) (a : Trace V K) :
    MM.Result (Square V K) := ⟨a.value,time v β h a.commands⟩

def agrees (v : Axis V) (β : MM.Bank) (h : 0 < b) (a : Trace V K)
    (p : Pulse (Square V K)) : Prop :=
  a.value = p.val ∧ time v β h a.commands = p.time

theorem time_append (v : Axis V) (β : MM.Bank) (h : 0 < b)
    (a r : List (Command V K)) :
    time v β h (a ++ r) = time v β h a + time v β h r := by
  simp only [time,List.map_append,List.sum_append]

theorem time_cons (v : Axis V) (β : MM.Bank) (h : 0 < b)
    (a : Command V K) (r : List (Command V K)) :
    time v β h (a::r) = charge v β h a + time v β h r := rfl

theorem time_nil (v : Axis V) (β : MM.Bank) (h : 0 < b) :
    time (K:=K) v β h [] = 0 := rfl

end
end FastLDMI.ClosedCapsule

/-! A batch follows the recursive return. The matrix operand of the next batch is the result of the previous one. -/

namespace FastLDMI.ClosedCapsule
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open Gliding.Queue
open scoped Matrix
noncomputable section

variable {V T I K W : Type}
variable [DecidableEq V] [Field K] {v : Axis V} {β : MM.Bank} {b : ℕ}

def replay (v : Axis V) (β : MM.Bank) (h : 0 < b) (X : Square V K) :
    Tape V K → Trace V K
  | [] => ⟨X,[.step .tag,.step .branch,.step .store]⟩
  | l::z =>
    let t := replay v β h X z
    let y := Queue.execute v β h false l t.value
    ⟨y.value,
      [.step .tag,.step .branch,.step .load,.step .load,.step .jump] ++ t.commands ++
      [.step .load,.step .load,.step .literal,.step .jump,.batch l t.value,
        .step .jump,.step .store,.step .jump]⟩

theorem replay_eq (v : Axis V) (β : MM.Bank) (h : 0 < b) (X : Square V K)
    (z : Tape V K) :
    readout v β h (replay v β h X z) = Session.replay v β h X z := by
  induction z with
  | nil => rfl
  | cons l z ih =>
    rw [replay,Session.replay,← ih]
    apply congrArg₂ MM.Result.mk
    · rfl
    simp only [readout,time_append,time_cons,time_nil,charge]
    change _ = _ + 12
    omega

def act (v : Axis V) (β : MM.Bank) (h : 0 < b) (z : Tape V K)
    (X : Square V K) : Trace V K :=
  let t := replay v β h X z
  ⟨t.value,.step .jump :: t.commands⟩

theorem act_eq (v : Axis V) (β : MM.Bank) (h : 0 < b) (z : Tape V K)
    (X : Square V K) :
    agrees v β h (act v β h z X) (Session.action v β h z X) := by
  rw [Session.action,← replay_eq]
  exact ⟨rfl,rfl⟩

def start (v : Axis V) (β : MM.Bank) (h : 0 < b) (X : Square V K) :
    Lead V K → Trace V K
  | .pass => ⟨X,[.step .load]⟩
  | .replay z => act v β h z X

theorem start_eq (v : Axis V) (β : MM.Bank) (h : 0 < b) (X : Square V K)
    (z : Lead V K) :
    agrees v β h (start v β h X z) (lead v β h z X) := by
  cases z with
  | pass => exact ⟨rfl,rfl⟩
  | replay => exact act_eq ..

end
end FastLDMI.ClosedCapsule
