import GMP.Panels.Trial

/-!
# Checked capped sweep over the central records

The query array, current mask and single witness buffer are passed
through all calls. The only loop bound is the paid array length.
A full batch stops as soon as the cap is attained.
-/

namespace GMP.Panels.Stack

open GMP.Cost Colors

/-- Height, cap, current count, query count, and the query array. -/
abbrev Schedule := (ℕ × ℕ × ℕ × ℕ) × Buffer
abbrev Station (S : Type) := Schedule × Payload S
abbrev Input (S : Type) := ((ℕ × ℕ) × Buffer) × Desk S × Output
abbrev Result (S : Type) := Payload S × ℕ

abbrev Trial (S : Type) := Routine Bit (Payload S × Dispatch.Keys) (Payload S × Bool)

def standard {S : Type} (D : Backend S) : Trial S := ⟨trial D,trial_checked D⟩

variable {S : Type} (D : Trial S)

def tally (p : Schedule × Payload S × Bool) : Run (Station S × Bool) :=
  branch (ret p.2.2) (fun _ =>
    let h := p.1.1.1
    let cap := p.1.1.2.1
    let count := p.1.1.2.2.1
    let total := p.1.1.2.2.2
    Cost.bind (add count 1) fun next =>
    Cost.bind (Cost.eq next cap) fun full =>
    ret ((((h,cap,next,total),p.1.2),p.2.1),full))
    (fun _ => ret ((p.1,p.2.1),false))

def single (idx : ℕ) (p : Station S) : Run (Station S × Bool) :=
  Cost.bind (read p.1.2 idx (0,0)) fun pair =>
  Cost.bind (frame D.run (p.1,p.2,p.1.1.1,pair)) tally

def scan (p : Station S) : Run (Station S) :=
  branch (Cost.eq p.1.1.2.1 0)
    (fun _ => ret p)
    (fun _ => repeatUntil p.1.1.2.2.2 (single D) p)

def launch (p : ((ℕ × ℕ) × Buffer) × Payload S) : Run (Result S) :=
  Cost.bind (size p.1.2) fun len =>
  let z := scan D (((p.1.1.1,p.1.1.2,0,len),p.1.2),p.2)
  ((z.1.2,z.1.1.1.2.2.1),z.2)

def prepare (p : Input S) : Run (Result S) :=
  Cost.bind (add p.1.1.1 1) fun len =>
  Cost.bind (extend (p,len) len ((0,0) : Names)) fun z =>
  launch D (z.1.1.1,(z.1.1.2.1,z.2),z.1.1.2.2)

theorem tally_checked : Checked Bit (tally (S := S)) := by certify_cost

theorem single_checked : Checked Bit (fun x : ℕ × Station S => single D x.1 x.2) := by
  certify_cost [Checked.frame (W := Schedule) D.checked,tally_checked (S := S)]

theorem scan_checked : Checked Bit (scan D) := by
  unfold scan
  apply Checked.branch (b := fun p : Station S => Cost.eq p.1.1.2.1 0)
    (p := ret) (q := fun p => repeatUntil p.1.1.2.2.2 (single D) p)
  · certify_cost
  · exact .value .arg
  · exact .repeatUntil (n := fun p : Station S => p.1.1.2.2.2) (by certify_cost)
      (single_checked D)

theorem launch_checked : Checked Bit (launch D) := by certify_cost [scan_checked D]

theorem prepare_checked : Checked Bit (prepare D) := by certify_cost [launch_checked D]

def pass : Routine Bit (Input S) (Result S) := ⟨prepare D,prepare_checked D⟩

def state (h cap count : ℕ) (queries : Buffer) (payload : Payload S) : Station S :=
  (((h,cap,count,queries.size),queries),payload)

def segment (h cap count : ℕ) (qs : Buffer) (p : Payload S) (len idx : ℕ) :=
  untilFrom (single D) len idx (state h cap count qs p)

end GMP.Panels.Stack
