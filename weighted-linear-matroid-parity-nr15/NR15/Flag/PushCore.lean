import NR15.Root.MdFrame
import NR15.Flag.PushFunds
import NR15.Flag.VirtualInvoice
import NR15.Root.MdSnowPay
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
noncomputable section
namespace NR15.Stairs.Lift
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Nested.Cut NR53.Wedge.Spin.Deferred.Ledger
open NR15 NR15.Root NR15.Root.Cargo NR15.Root.Mid NR15.Flag.StaticCost
open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express.Ledger (L rich logarithm)
open Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {Λ : ι → ℝ} {δ : ℝ}



abbrev Input (F : Type) := (ℕ × ℕ × ℕ × ℕ) × Lens.Limits × ℕ × ℕ × ℕ × Live F
def input (n p r d N H a b M m outer cutoff t : ℕ) (live : Live F) : Input F :=
  ((n,p,r,d),(N,H,a,b,M,m),outer,cutoff,t,live)

variable (w : Input F)

abbrev outer := w.2.2.1
abbrev cutoff := w.2.2.2.1
abbrev height := w.2.2.2.2.1
abbrev live := w.2.2.2.2.2
abbrev N := w.2.1.1
abbrev H := w.2.1.2.1
abbrev a := w.2.1.2.2.1
abbrev b := w.2.1.2.2.2.1
abbrev M := w.2.1.2.2.2.2.1
abbrev m := w.2.1.2.2.2.2.2
def blank : Insert.Input F := ((live w).1,height w+1,H w,M w)
def patch : Pivot.Scroller F := Insert.applyCut (blank w)

def vote (x : Input F × Pivot.Scroller F) : Lens.Request F :=
  let z := x.2.1
  let scope : Lens F :=
    ((z.width,(height x.1,1),outer x.1,z.cut),z.old,z.board.2.1)
  (x.1.2.1,(scope,(N x.1,H x.1*H x.1,cutoff x.1)),x.2)

def lens : Lens F := (vote (w,patch w)).2.1.1
def request : Lens.Request F := vote (w,patch w)
def data : Lens.Request F × Lens.Two F := (request w,Lens.Request.data (request w))

structure Can : Prop where
  insert : Insert.Can (blank w) (N w) (b w)
  ask : Lens.Request.Open (request w)

end NR15.Stairs.Lift

