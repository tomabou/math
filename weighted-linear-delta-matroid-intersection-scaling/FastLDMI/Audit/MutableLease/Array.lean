import FastLDMI.Blocking.Pipe.Scalar.Updates
import FastLDMI.Execution.Steps.Micro

/-! # A full tabulation in each assignment to a table of references

Each visited slot is either the selected key (use its new value) or an
untouched key (fetch its old reference). Only indices are compared, even
when the reference points to a whole vector or a mask. -/

open LDMI
namespace FastLDMI.Audit.MutableLease
open Blocking.Route.Pipe Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Steps Micro
noncomputable section
set_option maxHeartbeats 140000


open Scan.Machine.Code (visits)
variable {X B : Type} [DecidableEq X] (K : Type) [Field K] [DecidableEq K]

/-- Removing a change of the specification function leaves every event
and the value of the concrete interpreter intact. -/
theorem reinterpret {D E : Type} {f g : D → E} {n : ℕ}
    (p : Micro.Code K n f) (e : ∀ x, f x = g x) (x : D) :
    runMicro (p.asFunction e) x = runMicro p x := by
  have h := funext e
  subst g
  rfl

abbrev Input (X B : Type) := (X → B) × X × B

def cell (d : Axis X) (x : Input X B) (i : X) : Evaluation B :=
  let q := Micro.Code.input K (Input X B × X)
  let t := q.last.index d q.first.last.first
  let old := q.first.first.atIdx d q.last
  runMicro (Micro.Code.branch t q.first.last.last old) (x,i)

def flag (d : Axis X) (p : Finset X × X) (i : X) : Evaluation Bool :=
  let q := Micro.Code.input K ((Finset X × X) × X)
  let t := q.last.index d q.first.last
  runMicro (t.disj (q.first.first.mem d q.last)) (p,i)

theorem cell_exact (d : Axis X) (x : Input X B) (i : X) :
    (cell K d x i).Emits (if i = x.2.1 then x.2.2 else x.1 i)
      (if i = x.2.1 then 22 else 27) := by
  let q := Micro.Code.input K (Input X B × X)
  let t := q.last.index d q.first.last.first
  let old := q.first.first.atIdx d q.last
  let p := Micro.Code.branch t q.first.last.last old
  have h := micro_exact p (x,i)
  refine ⟨h.1.trans ?_,h.2.trans ?_⟩
  · change (if decide (i = x.2.1) then x.2.2 else x.1 i) = _
    simp
  · change 14 + 1 + (if decide (i = x.2.1) then 7 else 12) = _
    by_cases e : i = x.2.1 <;> simp [e]

theorem flag_exact (d : Axis X) (p : Finset X × X) (i : X) :
    (flag K d p i).Emits (decide (i = p.2) || decide (i ∈ p.1)) 28 := by
  unfold flag
  exact micro_exact _ _

variable [Fintype X]

theorem table (d : Axis X) (x : Input X B) :
    runMicro (putCode K d) x = Evaluation.array d (cell K d x) := by
  unfold putCode
  rw [reinterpret]
  rfl

theorem bits (d : Axis X) (p : Finset X × X) :
    runMicro (setCode K d) p = Evaluation.bitmap d (flag K d p) := by
  unfold setCode
  rw [reinterpret]
  rfl

end
end FastLDMI.Audit.MutableLease
