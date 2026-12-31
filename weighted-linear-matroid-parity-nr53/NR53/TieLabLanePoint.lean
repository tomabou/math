import NR53.TieLabLaneCapacity
import NR53.TieLabLaneLanding

/-! Install the search point with its exact small-block mask. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}

variable (y : Trip F)

def Trip.focus := small y.setting y.target
def Trip.beginAt := Guard.beginAt y.focus y.target y.slot
def Trip.entry := Guard.port y.focus y.beginAt
def Trip.side := y.t < y.u^5 ∨ y.u^8 < y.t

def Trip.point (h : y.side) : Guard.Point F :=
  ⟨y.focus,y.beginAt,y.N,y.x.2.1,y.x.1.matrix,y.c,y.interim,
   Guard.Model.started y.accepted y.labels y.shelf,h,y.room⟩

variable (z : Guard.Cell F)

def Trip.finished := y.close (Guard.state z) z.2.1.1.1

theorem Trip.present (ok : Guard.Model y.focus y.x.1.matrix y.c y.interim y.N z) :
    Output y (Guard.state z) z.2.1.1.1 :=
  ⟨ok.view.full,ok.view.ordered,ok.view.sums,⟨ok.view.room.row,ok.view.room.scale,
    ok.view.room.span,ok.view.room.page,ok.view.room.main⟩,ok.view.light,
    ok.view.scope.2,ok.labels⟩

end NR53.Branched.Rescan.Outer
