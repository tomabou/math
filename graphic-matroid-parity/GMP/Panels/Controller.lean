import GMP.Panels.Reply

/-!
# A checked five-call controller

Each lookup retains only the current numerical state and a bounded
tuple of arguments and previous replies.
-/

namespace GMP.Panels.Dispatch

open GMP.Cost

variable {S T : Type} (q : Routine Bit (S × Request) (S × Reply))

def step (req : T → Request) (s : S × T) : Run (S × T × Reply) :=
  let z := q.run (s.1,req s.2)
  ((z.1.1,s.2,z.1.2),z.2)

theorem step_checked {req : T → Request} (h : View Bit req) :
    Checked Bit (step q req) := by
  have save : Move Bit (fun x : S × T => (x,req x.2)) :=
    .save scalarRequest (.comp (.snd .arg) h)
  have rearrange : Move Bit (fun x : S × T => (x.2,x.1,req x.2)) :=
    .comp save (.comp (.split .swap .arg) .assoc)
  have back : Move Bit (fun x : T × S × Reply => (x.2.1,x.1,x.2.2)) :=
    .comp .unassoc (.comp (.split .swap .arg) .assoc)
  exact .output (.input rearrange (.frame q.checked)) back

abbrev One := Keys × Reply
abbrev Two := One × Reply
abbrev Three := Two × Reply
abbrev Four := Three × Reply
abbrev Five := Four × Reply

def first (k : Keys) : Request := (k,0,free)
def next (u : One) : Request := (u.1,1,free)
def sum (u : Two) : Request := (u.1.1,2,free)
def outer (u : Three) : Request := (u.1.1.1,0,exclude u.1.1.2)
def last (u : Four) : Request := (u.1.1.1.1,1,exclude u.1.1.1.2)
def collect (u : Five) : Replies :=
  (u.1.1.1.1.2,u.1.1.1.2,u.1.1.2,u.1.2,u.2)

theorem noBan : Scalar Bit (Bool × ℕ) := .pair .bit .index

theorem first_view : View Bit first :=
  .pair .arg (.pair (.lit .index 0) (.lit noBan free))

theorem next_view : View Bit next :=
  .pair (.fst .arg) (.pair (.lit .index 1) (.lit noBan free))

theorem sum_view : View Bit sum :=
  .pair (.fst (.fst .arg)) (.pair (.lit .index 2) (.lit noBan free))

theorem outer_view : View Bit outer := by
  have z : View Bit (fun u : Three => u) := .arg
  exact .pair z.fst.fst.fst (.pair (.lit .index 0)
    (.pair (.lit .bit true) z.fst.fst.snd.snd.snd.fst))

theorem last_view : View Bit last := by
  have z : View Bit (fun u : Four => u) := .arg
  exact .pair z.fst.fst.fst.fst (.pair (.lit .index 1)
    (.pair (.lit .bit true) z.fst.fst.fst.snd.snd.snd.fst))

theorem collect_view : View Bit collect := by
  have z : View Bit (fun u : Five => u) := .arg
  exact .pair z.fst.fst.fst.fst.snd (.pair z.fst.fst.fst.snd
    (.pair z.fst.fst.snd (.pair z.fst.snd z.snd)))

def conclude (u : S × Five) : Run (S × Signal) :=
  Cost.bind (controller (collect u.2)) fun t => ret (u.1,t)

theorem conclude_checked : Checked Bit (conclude (S := S)) := by
  have h : Expr Bit (fun u : S × Five => controller (collect u.2)) :=
    .input (.comp (.snd .arg) collect_view) controller_checked
  have move : Move Bit (fun x : (S × Five) × Signal => (x.1.1,x.2)) := .split .fst .arg
  exact .bind h (.value move)

def compare (s : S × Keys) : Run (S × Signal) :=
  Cost.bind (step q first s) fun a =>
  Cost.bind (step q next a) fun b =>
  Cost.bind (step q sum b) fun e =>
  Cost.bind (step q outer e) fun u =>
  Cost.bind (step q last u) conclude

theorem compare_checked : Checked Bit (compare q) :=
  .pipe (step_checked q first_view)
  (.pipe (step_checked q next_view)
  (.pipe (step_checked q sum_view)
  (.pipe (step_checked q outer_view)
  (.pipe (step_checked q last_view) conclude_checked))))

def comparator : Routine Bit (S × Keys) (S × Signal) := ⟨compare q,compare_checked q⟩

end GMP.Panels.Dispatch
