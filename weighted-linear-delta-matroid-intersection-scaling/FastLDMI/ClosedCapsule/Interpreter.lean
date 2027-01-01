import FastLDMI.ClosedCapsule.Program

/-! Each orientation first reads the optional action tag. A single pending right action separates the two orientations. The five local moves at each composition agree with the original three bindings and two reference reads. -/

namespace FastLDMI.ClosedCapsule
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open Gliding.Queue
open scoped Matrix
noncomputable section

variable {V T I K W : Type}
variable [DecidableEq V] [Field K] {v : Axis V} {β : MM.Bank} {b : ℕ}

def side (v : Axis V) (β : MM.Bank) (h : 0 < b) (a : Orient V K)
    (X : Square V K) : Trace V K :=
  let r := start v β h X a.first
  let s := act v β h a.second r.value
  ⟨s.value,
   [.step .load,.step .tag,.step .branch] ++ r.commands ++
   [.step .load,.step .jump] ++ s.commands⟩

def rates (v : Axis V) (β : MM.Bank) (h : 0 < b) (a : Middle V K)
    (X : Square V K) : Trace V K :=
  let t := act v β h a.layers X
  let p := Carry.right v (Carry.pending a.group a.rate) t.value
  ⟨p.val,t.commands ++ [.step .jump,.applyRates a.group a.rate t.value]⟩

def run (v : Axis V) (β : MM.Bank) (h : 0 < b) (a : Program V K)
    (X : Square V K) : Trace V K :=
  let u := side v β h a.enter X
  let t := rates v β h a.core u.value
  let z := side v β h a.leave t.value
  ⟨z.value,
    [.step .load,.step .load,.step .load,.step .jump] ++ u.commands ++
    [.step .load,.step .load,.step .jump] ++ t.commands ++
    [.step .load,.step .load,.step .jump] ++ z.commands⟩

omit [DecidableEq V] [Field K] in
theorem combine_time (p q : Session.Capsule V K) (X : Square V K) :
    (Layering.combine p q X).time = 5 + (p X).time + (q (p X).val).time := by
  simp only [Layering.combine,Pulse.bind_time,Pulse.ref_time,Pulse.ref_val]
  omega

omit [DecidableEq V] [Field K] in
theorem combine_value (p q : Session.Capsule V K) (X : Square V K) :
    (Layering.combine p q X).val = (q (p X).val).val := rfl

theorem side_eq (v : Axis V) (β : MM.Bank) (h : 0 < b) (a : Orient V K)
    (X : Square V K) :
    agrees v β h (side v β h a X) (orient v β h a X) := by
  obtain ⟨u,t⟩ := start_eq v β h X a.first
  simp only [true_and,agrees,side,orient,time_append,time_cons,time_nil,charge,u,t,
    combine_time,combine_value,(act_eq ..).1,(act_eq ..).2]
  omega

theorem rates_eq (v : Axis V) (β : MM.Bank) (h : 0 < b) (a : Middle V K)
    (X : Square V K) :
    agrees v β h (rates v β h a X) (middle v β h a X) := by
  simp only [true_and,agrees,rates,middle,Carry.issue,time_append,time_cons,time_nil,charge,
    Pulse.bind_val,Pulse.bind_time,(act_eq ..).1,(act_eq ..).2]
  omega

theorem run_eq (v : Axis V) (β : MM.Bank) (h : 0 < b) (a : Program V K)
    (X : Square V K) :
    agrees v β h (run v β h a X) (denote v β h a X) := by
  simp only [true_and,agrees,run,denote,time_append,time_cons,time_nil,charge,combine_time,
    combine_value,(side_eq ..).1,(side_eq ..).2,(rates_eq ..).1,(rates_eq ..).2]
  omega

end
end FastLDMI.ClosedCapsule

/-! The observable subroutine order contains each recorded batch once per occurrence. It contains exactly one rate update, between the two complete orientation passes. -/

namespace FastLDMI.ClosedCapsule
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open Gliding.Queue
open scoped Matrix
noncomputable section

variable {V T I K W : Type}
variable [DecidableEq V] [Field K] {v : Axis V} {β : MM.Bank} {b : ℕ}

inductive Job (V K : Type)
  | batch (items : List (Slot V K))
  | applyRates (m : V → V) (f : V → K)

def job : Command V K → Option (Job V K)
  | .step _ => none
  | .batch s _ => some (.batch s)
  | .applyRates m f _ => some (.applyRates m f)

def jobs (t : Trace V K) := t.commands.filterMap job

def scheduled (z : Tape V K) : List (Job V K) := z.reverse.map Job.batch

def opening : Lead V K → List (Job V K)
  | .pass => []
  | .replay z => scheduled z

def orientation (a : Orient V K) := opening a.first ++ scheduled a.second

theorem replay_order (v : Axis V) (β : MM.Bank) (h : 0 < b) (X : Square V K)
    (z : Tape V K) : jobs (replay v β h X z) = scheduled z := by
  induction z with
  | nil => rfl
  | cons l z ih =>
    simp only [jobs] at ih
    rw [jobs,replay]
    simp only [List.filterMap_append,List.filterMap_cons,List.filterMap_nil,job,
      List.nil_append,ih]
    simp only [scheduled,List.reverse_cons,List.map_append,List.map_cons,List.map_nil]

theorem act_order (v : Axis V) (β : MM.Bank) (h : 0 < b) (z : Tape V K)
    (X : Square V K) : jobs (act v β h z X) = scheduled z := replay_order ..

theorem start_order (v : Axis V) (β : MM.Bank) (h : 0 < b) (X : Square V K)
    (z : Lead V K) : jobs (start v β h X z) = opening z := by
  cases z with
  | pass => rfl
  | replay => exact act_order ..

theorem side_order (v : Axis V) (β : MM.Bank) (h : 0 < b) (a : Orient V K)
    (X : Square V K) : jobs (side v β h a X) = orientation a := by
  rw [jobs,side,orientation,← start_order v β h X a.first,
    ← act_order v β h a.second (start v β h X a.first).value]
  simp only [jobs,List.filterMap_append,List.filterMap_cons,List.filterMap_nil,job,
    List.nil_append,List.append_nil]

theorem rates_order (v : Axis V) (β : MM.Bank) (h : 0 < b) (a : Middle V K)
    (X : Square V K) :
    jobs (rates v β h a X) = scheduled a.layers ++ [.applyRates a.group a.rate] := by
  rw [jobs,rates,← act_order v β h a.layers X]
  simp only [jobs,List.filterMap_append,List.filterMap_cons,List.filterMap_nil,job]

theorem run_order (v : Axis V) (β : MM.Bank) (h : 0 < b) (a : Program V K)
    (X : Square V K) :
    jobs (run v β h a X) =
      orientation a.enter ++ (scheduled a.core.layers ++ [.applyRates a.core.group a.core.rate])
        ++ orientation a.leave := by
  let u := side v β h a.enter X
  let t := rates v β h a.core u.value
  rw [← side_order v β h a.enter X,← rates_order v β h a.core u.value,
    ← side_order v β h a.leave t.value]
  simp only [jobs,run,t,u,List.filterMap_append,List.filterMap_cons,List.filterMap_nil,job,
    List.nil_append,List.append_nil]

end
end FastLDMI.ClosedCapsule

/-! Numerical execution in a single pass. Each replay or matrix update returns its result and its own time together. No trace construction or interpretation is needed to obtain either component. -/

namespace FastLDMI.ClosedCapsule
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open Gliding.Queue
open scoped Matrix
noncomputable section

variable {V T I K W : Type}
variable [DecidableEq V] [Field K] {v : Axis V} {β : MM.Bank} {b : ℕ}

def paid (p : Pulse (Square V K)) : MM.Result (Square V K) := ⟨p.val,p.time⟩

def play (v : Axis V) (β : MM.Bank) (h : 0 < b) (z : Tape V K)
    (X : Square V K) : MM.Result (Square V K) :=
  let p := Session.replay v β h X z
  ⟨p.value,1+p.cost⟩

def openAt (v : Axis V) (β : MM.Bank) (h : 0 < b) (X : Square V K) :
    Lead V K → MM.Result (Square V K)
  | .pass => ⟨X,1⟩
  | .replay z => play v β h z X

theorem openAt_eq (v : Axis V) (β : MM.Bank) (h : 0 < b) (X : Square V K)
    (z : Lead V K) :
    openAt v β h X z = paid (lead v β h z X) := by
  cases z <;> rfl

def passSide (v : Axis V) (β : MM.Bank) (h : 0 < b) (a : Orient V K)
    (X : Square V K) : MM.Result (Square V K) :=
  let x := openAt v β h X a.first
  let y := play v β h a.second x.value
  ⟨y.value,5+x.cost+y.cost⟩

theorem passSide_eq (v : Axis V) (β : MM.Bank) (h : 0 < b) (a : Orient V K)
    (X : Square V K) :
    passSide v β h a X = paid (orient v β h a X) := by
  rw [passSide,openAt_eq]
  simp only [paid,orient,combine_value,combine_time]
  rfl

def passMiddle (v : Axis V) (β : MM.Bank) (h : 0 < b) (a : Middle V K)
    (X : Square V K) : MM.Result (Square V K) :=
  let x := play v β h a.layers X
  let y := Carry.right v (Carry.pending a.group a.rate) x.value
  ⟨y.val,x.cost+1+y.time⟩

theorem passMiddle_eq (v : Axis V) (β : MM.Bank) (h : 0 < b) (a : Middle V K)
    (X : Square V K) :
    passMiddle v β h a X = paid (middle v β h a X) := rfl

def compute (v : Axis V) (β : MM.Bank) (h : 0 < b) (a : Program V K)
    (X : Square V K) : MM.Result (Square V K) :=
  let x := passSide v β h a.enter X
  let y := passMiddle v β h a.core x.value
  let z := passSide v β h a.leave y.value
  ⟨z.value,5+(5+x.cost+y.cost)+z.cost⟩

theorem compute_eq (v : Axis V) (β : MM.Bank) (h : 0 < b) (a : Program V K)
    (X : Square V K) :
    compute v β h a X = paid (denote v β h a X) := by
  simp only [compute,passSide_eq,passMiddle_eq,paid,denote,combine_value,combine_time]

theorem compute_trace (v : Axis V) (β : MM.Bank) (h : 0 < b) (a : Program V K)
    (X : Square V K) :
    compute v β h a X = readout v β h (run v β h a X) := by
  obtain ⟨u,t⟩ := run_eq v β h a X
  rw [compute_eq,readout,u,t]
  rfl

end
end FastLDMI.ClosedCapsule
