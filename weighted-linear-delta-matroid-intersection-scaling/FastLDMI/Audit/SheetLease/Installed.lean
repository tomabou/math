import FastLDMI.Audit.SheetLease.Rule
import FastLDMI.Audit.SheetLease.Trigger
import FastLDMI.Execution.Subcall.Prepare
import FastLDMI.Audit.CallTree.Selected

/-! # The actual two pricing commands and the parameters of the selected bank -/

open Matrix Finset LDMI
namespace FastLDMI.Audit.SheetLease
open Arbor Tier
open PrivateBatch (paid)
noncomputable section
set_option maxHeartbeats 46000
set_option maxRecDepth 3600
set_option synthInstance.maxSize 2600

open Global Subcalls
variable {m i : ℕ} {K : Type} [Field K] [DecidableEq K]

def Installed (G : MM.Kernels) (p : Bank m i K) :=
  p.pricer = Readings.pricer p.cfg (Gliding.Weak.program G.menu) (External.patch G 4)

theorem selected (P : Program) (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    Installed P.matrices (P.selected K n x y) := rfl

variable (G : MM.Kernels) (p : Bank m i K) (r : Raw.Page m i K)

def one (b : Bool) := consume G 4 p.cfg (Gliding.Weak.program G.menu) r.digits b r.mem
def last := finishAt G 4 p.cfg (Gliding.Weak.program G.menu) r.digits
def pages := Pages.fixed p.cfg p.pricer r.digits

def opened (L : ℕ) :=
  Growth.Recorded (pages p r) (last G p r) p.base p.power (r.mem,L)

def marked (b : Bool) := Frame (Local (one G p r b)) r

def prepared (L : ℕ) := Frame (Called r L (opened G p r L)) r

variable {G p r} (h : Installed G p)
include h

theorem one_eq (r : Raw.Page m i K) (b : Bool) :
    Verified (one G p r b) (Lower.consume p.cfg p.pricer r.digits b r.mem) := by
  unfold Installed at h
  rw [h]
  exact consume_eq ..

theorem last_eq (r : Raw.Page m i K) (z : Tail.Progress (CallTree.Tips m i) (Fin i) K × ℕ × ℕ) :
    Verified (last G p r z) ((pages p r).finish z) := by
  unfold pages
  unfold Installed at h
  rw [h]
  exact finishAt_eq ..

theorem captures_marked (B : Grid m i) (r : Raw.Page m i K) (b : Bool) :
    Captures (Global.execute p B r (.consume b)) (marked G p r b) :=
  through (a:=Global.Action.calcOn (Lower.consume p.cfg p.pricer r.digits b r.mem))
    rfl (evaluated (one_eq h r b))

theorem marked_ok (r : Raw.Page m i K) (b : Bool) : Complete (marked G p r b) :=
  (unique_local (one_eq h r b)).frame r

theorem captures_open (r : Raw.Page m i K) (L : ℕ) :
    Captures (Tail.prepare p.cfg p.pricer r.digits p.base p.power (r.mem,L)) (opened G p r L) := by
  intro x k
  exact Growth.equivalent (last_eq h r) (Pages.prepare_exact (R:=p.base) (D:=p.power) p.cfg p.pricer r.digits)

theorem opened_ok (r : Raw.Page m i K) (L : ℕ) : Complete (opened G p r L) where
  placed := fun ⦃_ _ _⦄ d => Growth.Recorded.placed (last_eq h r) d
  single := fun ⦃_ _ _ _ _ _⦄ d e => Growth.Recorded.fixed d e

theorem captures_prepared (B : Grid m i) (r : Raw.Page m i K) (L : ℕ) :
    Captures (Global.execute p B r (.prepare L)) (prepared G p r L) :=
  through (a:=Global.Action.invoke (Tail.prepare p.cfg p.pricer r.digits p.base p.power)
      (Pulse.join r.mem L)) rfl
    (invoked (op:=Tail.prepare p.cfg p.pricer r.digits p.base p.power) (captures_open h r L))

theorem prepared_ok (r : Raw.Page m i K) (L : ℕ) : Complete (prepared G p r L) :=
  ((opened_ok h r L).called r L).frame r


end
end FastLDMI.Audit.SheetLease
