import GMP.Time.Compose
import GMP.Time.Scalar
import GMP.Time.Search.Grow
import GMP.Time.Search.Drive

/-!
# A uniform program for the synchronous rounds

The input consists of a round bound, the two grid dimensions and a
working state. The program computes numerical stopping guards by index
arithmetic. Grow and Join each call the event dispatcher once per day.
The outer loop stops as soon as a hit flag is set.
-/

namespace GMP.Search.Ordered

open UMP.HI

abbrev Dims := ℕ × ℕ
abbrev Day := ℕ × Dims
abbrev Ticket (Q : Type) := Day × Q
abbrev Daily (Q V : Type) := Dims × Marked Q V

structure Rounds (Q X Y V : Type) where
  lower : Device GrowKey Q X V
  upper : Device JoinKey Q Y V
  enter : ℕ × Q → Cost.Run Q
  bridge : Q → Cost.Run Q

namespace Rounds

variable {Q X Y V : Type} (E : Rounds Q X Y V)

/-- One extra slot suffices to detect exhaustion. -/
def lowerFuel : Day → Cost.Run ℕ :=
  Cost.binary Cost.add
    (Cost.binary Cost.mul (Cost.ref (fun d => d.2.1)) (Cost.ref (fun d => d.2.2)))
    (Cost.ref (fun _ => 1))

def upperFuel : Day → Cost.Run ℕ :=
  Cost.binary Cost.add
    (Cost.binary Cost.mul
      (Cost.binary Cost.add (Cost.ref (fun d => d.1)) (Cost.ref (fun _ => 1)))
      (Cost.binary Cost.mul (Cost.ref (fun d => d.2.1)) (Cost.ref (fun d => d.2.1))))
    (Cost.ref (fun _ => 1))

theorem lowerFuel_eq (k w i : ℕ) : lowerFuel (k,w,i) = (w*i+1,6) := rfl
theorem upperFuel_eq (k w i : ℕ) :
    upperFuel (k,w,i) = ((k+1)*(w*w)+1,12) := rfl

def lowerStart : Ticket Q → Cost.Run (Ticket Q) :=
  Cost.keep Prod.fst (fun z => E.enter (z.1.1,z.2))

def lowerCall : Ticket Q × ℕ → Cost.Run (Day × Marked Q V) :=
  Cost.keep (fun z => z.1.1) (fun z => E.lower.run (z.2,z.1.2))

def grow (z : Ticket Q) : Cost.Run (Day × Marked Q V) :=
  Cost.bind (E.lowerStart z) (fun t =>
    Cost.bind (lowerFuel t.1) (fun n => E.lowerCall (t,n)))

def upperStart : Ticket Q → Cost.Run (Ticket Q) :=
  Cost.keep Prod.fst (fun z => E.bridge z.2)

def join (z : Ticket Q) : Cost.Run (Marked Q V) :=
  Cost.bind (E.upperStart z) (fun t =>
    Cost.bind (upperFuel t.1) (fun n => E.upper.run (n,t.2)))

def finish (z : Day × Marked Q V) : Cost.Run (Marked Q V) :=
  Cost.branch (Cost.ret z.2.2.1) (fun _ => Cost.ret z.2) (fun _ => E.join (z.1,z.2.1))

def round (z : Ticket Q) := Cost.bind (E.grow z) E.finish

def body (z : ℕ × Daily Q V) : Cost.Run (Daily Q V × Bool) :=
  let out := E.round ((z.1,z.2.1),z.2.2.1)
  (((z.2.1,out.1),out.1.2.1),out.2)

def run (z : ℕ × Dims × Q) : Cost.Run (Marked Q V) :=
  let out := Cost.finiteUntil E.body (z.1,z.2.1,z.2.2,E.lower.miss)
  (out.1.2,out.2)

variable (F : Type) [Field F] [DecidableEq F]

/-- Uniformity of each constituent procedure. -/
structure Checked : Prop where
  lower : E.lower.Checked F
  upper : E.upper.Checked F
  enter : Cost.Checked F E.enter
  bridge : Cost.Checked F E.bridge

namespace Checked

variable {F E}

omit [Field F] [DecidableEq F] in
theorem day : Cost.Scalar F Day := .pair .index (.pair .index .index)

theorem lower_fuel : Cost.Expr F lowerFuel :=
  .binary .add
    (.binary .mul (.ref .index (.fst (.snd .arg))) (.ref .index (.snd (.snd .arg))))
    (.ref .index (.lit .index 1))

theorem upper_fuel : Cost.Expr F upperFuel :=
  .binary .add
    (.binary .mul (.binary .add (.ref .index (.fst .arg)) (.ref .index (.lit .index 1)))
      (.binary .mul (.ref .index (.fst (.snd .arg))) (.ref .index (.fst (.snd .arg)))))
    (.ref .index (.lit .index 1))

variable (h : E.Checked F)
include h

theorem grow : Cost.Checked F E.grow := by
  have init : Cost.Checked F E.lowerStart :=
    (Cost.Checked.input (p := fun z : Ticket Q => (z.1.1,z.2))
      (.split .fst .arg) h.enter).keep day (.fst .arg)
  have call : Cost.Checked F E.lowerCall :=
    (Cost.Checked.input (p := fun z : Ticket Q × ℕ => (z.2,z.1.2))
      (.comp (.split .snd .arg) .swap) h.lower.run).keep day (.fst (.fst .arg))
  exact Cost.Checked.pipe init (Cost.Checked.bind (p := fun t : Ticket Q => lowerFuel t.1)
    (.input (.fst .arg) lower_fuel) call)

theorem join : Cost.Checked F E.join := by
  have init : Cost.Checked F E.upperStart :=
    (Cost.Checked.input (p := fun z : Ticket Q => z.2) .snd h.bridge).keep day (.fst .arg)
  have call : Cost.Checked F (fun z : Ticket Q × ℕ => E.upper.run (z.2,z.1.2)) :=
    .input (.comp (.split .snd .arg) .swap) h.upper.run
  exact Cost.Checked.pipe init (Cost.Checked.bind (p := fun t : Ticket Q => upperFuel t.1)
    (.input (.fst .arg) upper_fuel) call)

theorem round : Cost.Checked F E.round := by
  apply Cost.Checked.pipe h.grow (q := E.finish)
  apply Cost.Checked.branch (b := fun z : Day × Marked Q V => Cost.ret z.2.2.1)
    (p := fun z => Cost.ret z.2) (q := fun z => E.join (z.1,z.2.1))
  · exact .value .bit (.fst (.snd (.snd .arg)))
  · exact .value .snd
  exact .input (.split .arg .fst) h.join

theorem body : Cost.Checked F E.body := by
  have step := Cost.Checked.input (p := fun z : ℕ × Daily Q V => ((z.1,z.2.1),z.2.2.1))
    (.comp (.split .arg (.split .arg .fst)) .unassoc) h.round
  have saved := step.keep (.pair .index .index) (.fst (.snd .arg))
  exact .output saved (.save .bit (.fst (.snd (.snd .arg))))

theorem run : Cost.Checked F E.run := by
  have m : Cost.Move F (fun z : ℕ × Dims × Q => (z.1,z.2.1,z.2.2,E.lower.miss)) :=
    .split .arg (.split .arg (.save h.lower.mark (.lit h.lower.mark _)))
  exact .output (Cost.Checked.input m h.body.finiteUntil) .snd

end Checked

def routine (h : E.Checked F) : Cost.Routine F (ℕ × Dims × Q) (Marked Q V) :=
  ⟨E.run,h.run⟩

end Rounds
end GMP.Search.Ordered
