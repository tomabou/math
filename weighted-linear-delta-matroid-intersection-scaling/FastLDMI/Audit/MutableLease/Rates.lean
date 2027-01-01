import FastLDMI.Audit.MutableLease.Clock
import FastLDMI.Blocking.Pipe.Scalar.MemoCells

/-! # Dynamic time of the concrete five-array insertion -/

open LDMI
namespace FastLDMI.Audit.MutableLease
open Blocking.Route.Pipe Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Steps Micro
noncomputable section
set_option maxHeartbeats 140000


open Blocking.Route
variable {X I K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] (w : Zone I X K)

theorem shelf_clock (b : Memo X I K) (a : X) (x : I → K) :
    (addCell w).time (b,a,x) = 88 + 125*w.dex.len := by
  change (12 + (setCode K w.dex).time (b.used,a) + 1) +
    ((19 + (putCode K w.dex).time (b.val,a,x) + 1) +
     ((19 + (putCode K w.dex).time (b.key,a,a) + 1) +
       (15 + (putCode K w.dex).time (b.mask,a,(∅ : Finset I)) + 1) + 2) + 2) + 2 + 11 + 1 = _
  rw [set_time]
  have g := put_time K w.dex (b.val,a,x)
  have j := put_time K w.dex (b.key,a,a)
  have z := put_time K w.dex (b.mask,a,(∅ : Finset I))
  omega

theorem full_clock (b : CacheBook I X K) (a : X) (x : I → K) :
    (newMemo w).time (b,a,x) = 116 + 156*w.dex.len := by
  change 10 + (addCell w).time (b.1,a,x) + 1 +
    (15 + (putCode K w.dex).time (b.2,a,(none : Option I)) + 1) + 2 = _
  rw [shelf_clock]
  have h := put_time K w.dex (b.2,a,(none : Option I))
  omega

end
end FastLDMI.Audit.MutableLease
