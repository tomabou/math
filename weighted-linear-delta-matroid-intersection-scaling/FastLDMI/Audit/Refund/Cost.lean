import FastLDMI.Execution.Directory.Public

/-! # Costs of writes to a live directory, with and without a reset

All formulas below are derived from the event list of the actual
operation. No credit appears in this part of the calculation. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}
    {c : Current X} {u : Registry q} {a : ℕ}

def changes : Command X → Bool
  | .add .. | .fuse .. => true
  | .find .. => false

/-- Cost of writing a point or fusing two classes without a reset.
A find has no writing part. Its query is still charged separately. -/
def ordinary (a : ℕ) : Command X → ℕ
  | .add .. => 56
  | .fuse .. => 122 + 8*a
  | .find .. => 0

def surcharge (q : Room d) (a : ℕ) :=
  if a+1 < q.interval then 0 else 83 + 33*d.axis.len

theorem reset_time (d : Arms.Dag.Order X) (r : Directory X) :
    (Directory.reset d r).cost = 78 + 33*d.axis.len := by
  simp only [Directory.reset,Directory.start,build]
  scalar_charges

theorem merge_time (r : Directory X) (x y : X) :
    (r.merge x y).cost = 100 + 8*r.age := by
  simp only [Directory.merge,replaceCost,List.length_cons,Directory.age]
  scalar_charges

theorem after_time (q : Room d) {v : Result (Directory X)}
    (h : v.value.age = a+1) :
    (Directory.after q v).cost = v.cost + 22 + surcharge q a := by
  simp only [Directory.after,Directory.renew,h,surcharge]
  split
  · dsimp only
    scalar_charges
  · simp only [reset_time]
    scalar_charges

theorem add_time (q : Room d) (r : Directory X) (x : X) (p : Bool) :
    (Directory.introduce q r x p).cost = 56 + surcharge q r.age := by
  rw [Directory.introduce,after_time q (Directory.age_admit r x p)]
  rfl

theorem fuse_time (q : Room d) (r : Directory X) (x y : X) :
    (Directory.combine q r x y).cost = 122 + 8*r.age + surcharge q r.age := by
  rw [Directory.combine,after_time q (Directory.age_merge r x y),merge_time]
  omega

theorem step_time (q : Room d) (h : Good c) (s : Workspace X)
    (k : Command X) (w : changes k = true) :
    (step q c s k).events.length = ordinary c.edits k + surcharge q c.edits := by
  have e : c.edits = c.data.age := h
  cases k with
  | add x p =>
    simp only [step,ordinary,e]
    exact (after_ok q c.data.age (admit c.data x p) s
      (u:=c.data.admit x p) (admit_exact ..) (Directory.age_admit ..)).2.2.trans
      (add_time ..)
  | fuse x y =>
    simp only [step,ordinary,e]
    exact (after_ok q c.data.age (merge c.data x y) s
      (u:=c.data.merge x y) (merge_exact ..) (Directory.age_merge ..)).2.2.trans
      (fuse_time ..)
  | find => contradiction

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
