import GMP.Epoch.Runner
import GMP.Near.Replay.Coherent

/-!
# Operations on opposite orientations

The second call receives the same external store that the first
call returned. There is one sequencing charge for each pair of calls.
-/

namespace GMP.Epoch

open GMP.Queries.Digit GMP.Cost GMP.Near.Engine
open GMP.Near.Bins (Snapshot Changes)
open GMP.Near.Pure (Values)
open GMP.Near.Short (Menu)
open GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)

variable {E : Type} {c d k j : ℕ} {f b : Bool}

variable {X Y Z T : Type}

def both (l : X × E → Run (Y × E)) (r : Z × E → Run (T × E))
    (v : (X × Z) × E) : Run ((Y × T) × E) :=
  Cost.bind (frame l (v.1.2,v.1.1,v.2)) fun w =>
    let q := frame r (w.2.1,w.1,w.2.2)
    (((q.1.1,q.1.2.1),q.1.2.2),q.2)

theorem both_checked {l : X × E → Run (Y × E)} {r : Z × E → Run (T × E)}
    (h : Checked Bit l) (k : Checked Bit r) : Checked Bit (both l r) := by
  unfold both
  certify_cost [h,k]

theorem both_eq {l : X × E → Run (Y × E)} {r : Z × E → Run (T × E)}
    {x : X} {z : Z} {e : E} (a : (l (x,e)).1.2 = e) (b : (r (z,e)).1.2 = e) :
    both l r ((x,z),e) =
    ((((l (x,e)).1.1,(r (z,e)).1.1),e),(l (x,e)).2+(r (z,e)).2+1) := by
  simp only [both,frame,Cost.bind,a,b]

abbrev Package := ℕ × Near.Source 4 × Near.Aggregate.Axes
def item (x : Batch 4) : Package := (x.cuts,x.s,x.r)

def sizeOfDay (t : ℕ) := (96*t,Near.Replay.copies t)

def sizeCode : Formula Bit sizeOfDay := by fixed_formula [Near.Replay.copiesCode]

namespace Runner

variable (a : Runner E)

def store (z : Package × E) := a.start (z.1.1,z.1.2.1,z.1.2.2,z.2)
def wake (z : ((ℕ × ℕ) × a.Ice) × E) := a.run (z.1.1,z.1.2,z.2)
theorem store_checked : Checked Bit a.store := by
  unfold store
  certify_cost [a.start_checked]
theorem wake_checked : Checked Bit a.wake :=
  by
    have b := Checked.input (.assoc (F:=Bit) (X:=ℕ × ℕ) (Y:=a.Ice) (Z:=E)) a.run_checked
    exact b

end Runner

namespace Duo

variable (a : Duo E)

def launch : (Package × Package) × E → Run a.Ready := both a.l.store a.r.store
def freeze : a.Active → Run a.Ready := both a.l.stop a.r.stop
def openAt (z : (ℕ × ℕ) × a.Ready) : Run a.Active :=
  both a.l.wake a.r.wake (((z.1,z.2.1.1),(z.1,z.2.1.2)),z.2.2)

theorem launch_checked : Checked Bit a.launch := both_checked a.l.store_checked a.r.store_checked
theorem freeze_checked : Checked Bit a.freeze := both_checked a.l.stop_checked a.r.stop_checked
theorem open_checked : Checked Bit a.openAt := by
  have split : Move Bit (fun z : (ℕ × ℕ) × a.Ready =>
      (((z.1,z.2.1.1),(z.1,z.2.1.2)),z.2.2)) := by certify_cost
  have res := Checked.input split (both_checked a.l.wake_checked a.r.wake_checked)
  exact res

def activate (z : ℕ × a.Ready) : Run a.Active :=
  Cost.bind (frame sizeCode.run (z.2,z.1)) fun x => a.openAt (x.2,x.1)

theorem activate_checked : Checked Bit a.activate := by
  have result := Checked.input (.swap (F:=Bit)) (Checked.pipe (.frame (.observe sizeCode.check))
    (Checked.input .swap a.open_checked))
  exact result

noncomputable def activationCost := sizeCode.bounded.choose+2

theorem activate_eq (w : ℕ) (v : a.Ready) :
    let y := a.openAt (sizeOfDay w,v)
    a.activate (w,v) = (y.1,(sizeCode.run w).2+y.2+1) := by
  simp only [activate,frame,Cost.bind,sizeCode.value]

end Duo

end GMP.Epoch
