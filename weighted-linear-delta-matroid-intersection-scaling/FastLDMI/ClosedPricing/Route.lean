import FastLDMI.ClosedActions.Call

/-! Local route dispatch is included even for a single segment. Matrix instructions carry the actual operands and a positive width. -/

namespace FastLDMI.ClosedPricing
open LDMI Gliding Arbor Tier
open scoped Matrix
noncomputable section

variable {V T I K : Type}
variable [DecidableEq V] [Field K]
open ClosedActions ClosedCapsule

inductive Op (V K : Type) where
  | step (e : Steps.Event)
  | side (b : ℕ) (h : 0 < b) (t : Orient V K) (X : Square V K)
  | middle (b : ℕ) (h : 0 < b) (t : Middle V K) (X : Square V K)

structure Record (V K : Type) where
  value : Square V K
  ops : List (Op V K)

def ticks (v : Axis V) (β : MM.Bank) : Op V K → ℕ
  | .step _ => 1
  | .side _ h t X => (passSide v β h t X).cost
  | .middle _ h t X => (passMiddle v β h t X).cost

def meter (v : Axis V) (β : MM.Bank) (l : List (Op V K)) := (l.map (ticks v β)).sum

def read (v : Axis V) (β : MM.Bank) (x : Record V K) :=
  MM.Result.mk x.value (meter v β x.ops)

theorem meter_append (v : Axis V) (β : MM.Bank) (a b : List (Op V K)) :
    meter v β (a ++ b) = meter v β a + meter v β b := by
  simp only [meter,List.map_append,List.sum_append]

/-- Load the route, read its tag and branch. Load the saved segment, its
width and its program. Each of the three block addresses is read once.
The final transfer goes to the continuation selected by the branch. -/
def frame (v : Axis V) (β : MM.Bank) (a : Saved V K) (X : Square V K) :
    Record V K :=
  let x := passSide v β a.pos a.body.enter X
  let y := passMiddle v β a.pos a.body.core x.value
  let z := passSide v β a.pos a.body.leave y.value
  ⟨z.value,[.step .load,.step .tag,.step .branch,.step .load,.step .load,.step .load,
    .step .load,.side a.width a.pos a.body.enter X,
    .step .load,.middle a.width a.pos a.body.core x.value,
    .step .load,.side a.width a.pos a.body.leave y.value,.step .jump]⟩

theorem frame_eq (v : Axis V) (β : MM.Bank) (a : Saved V K) (X : Square V K) :
    read v β (frame v β a X) = applySegment v β a X := by
  simp only [read,frame,meter,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    ticks,applySegment,ClosedCapsule.compute]
  congr 1
  omega

def localStep : Op V K → Option Steps.Event
  | .step e => some e
  | _ => none

theorem frame_local (v : Axis V) (β : MM.Bank) (a : Saved V K) (X : Square V K) :
    (frame v β a X).ops.filterMap localStep =
      [.load,.tag,.branch,.load,.load,.load,.load,.load,.load,.jump] := rfl

end
end FastLDMI.ClosedPricing

/-! Recover the full recorded route, every transfer to a later segment, and the one jump between the two routes. -/

namespace FastLDMI.ClosedPricing
open LDMI Gliding Arbor Tier
open scoped Matrix
noncomputable section

variable {V T I K : Type}
variable [DecidableEq V] [Field K]
open ClosedActions ClosedCapsule

def after (x : Record V K) (r : List (Op V K)) (f : Square V K → Record V K) :=
  let y := f x.value
  Record.mk y.value (x.ops ++ r ++ y.ops)

theorem after_eq (v : Axis V) (β : MM.Bank) (x : Record V K) (r : List (Op V K))
    (f : Square V K → Record V K) :
    read v β (after x r f) =
      let a := read v β x
      let b := read v β (f a.value)
      MM.Result.mk b.value (a.cost+meter v β r+b.cost) := by
  simp only [read,after,meter_append]

/-- Fetch the tail pointer, pass it on, do the same with the matrix
reference, then transfer control to the loop header. -/
def transfer : List (Op V K) :=
  [.step .load,.step .store,.step .load,.step .store,.step .jump]

theorem transfer_ticks (v : Axis V) (β : MM.Bank) :
    meter (K:=K) v β transfer = 5 := rfl

def walk (v : Axis V) (β : MM.Bank) (X : Square V K) : Route V K → Record V K
  | .one a => frame v β a X
  | .more a r =>
    after (frame v β a X) transfer fun Y => walk v β Y r

theorem walk_eq (v : Axis V) (β : MM.Bank) (X : Square V K) (r : Route V K) :
    read v β (walk v β X r) = execute v β X r := by
  induction r generalizing X with
  | one a => exact frame_eq ..
  | more a r ih =>
    simp only [walk,after_eq,frame_eq,ih,execute,transfer_ticks]
    rw [Nat.add_comm _ 5]

theorem walk_local (v : Axis V) (β : MM.Bank) (X : Square V K) (r : Route V K) :
    ((walk v β X r).ops.filterMap localStep).length = 10 + 15*r.joins := by
  induction r generalizing X with
  | one a => rfl
  | more a r ih =>
    simp only [walk,after,List.filterMap_append,List.length_append,frame_local,ih,
      Route.joins]
    change 10 + 5 + _ = _
    omega

def through (v : Axis V) (β : MM.Bank) (p : ClosedActions.Pair V K) (X : Square V K) :=
  after (walk v β X p.1) [.step .jump] fun Y => walk v β Y p.2

theorem through_eq (v : Axis V) (β : MM.Bank) (p : ClosedActions.Pair V K)
    (X : Square V K) :
    read v β (through v β p X) = applyPair v β p X := by
  simp only [through,after_eq,walk_eq]
  rfl

theorem actual_pair (v : Axis V) (β : MM.Bank) (p : ClosedActions.Pair V K)
    (X : Square V K) :
    read v β (through v β p X) = paid (dual v β p X) :=
  (through_eq ..).trans (applyPair_eq ..)

end
end FastLDMI.ClosedPricing
