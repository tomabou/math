import NR15.Root.MdTransitPaid
import NR15.Root.MdCycleFee
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR53.Branched NR53.Phys NR53.Repair NR53.Wedge
open Spin Spin.Deferred Spin.Deferred.Nested NR53.Wedge.Spin.Deferred.Ledger
open NR15.Root.Mid NR15.Root.Pivot NR15.Run
open NR15.Flag.Macro.Migrate NR53.Wedge.Spin.Deferred.Nested.Cycle
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ} {δ : ℝ}
  {n d N H a b M j k : ℕ}


abbrev Dispatch (F : Type) := (ℕ × ℕ × Pivot.Card F) × Binder F × Side F

def dispatchAt (n d N H a b M : ℕ) (x : Pivot.Scroller F)
    (log : Binder F) (r : ℕ) (z : EntryData F) (mask : Mem Bool) : Dispatch F :=
  ((n,d,x,N,H,a,b,M),log,side r z.1 z.2.1 z.2.2.1 mask)

namespace Dispatch
variable (x : Dispatch F)
abbrev n₀ := x.1.1
abbrev d₀ := x.1.2.1
abbrev tape := x.1.2.2
abbrev limits := x.tape.2
abbrev view := x.tape.1
abbrev N₀ := x.limits.1
abbrev H₀ := x.limits.2.1
abbrev lo := x.limits.2.2.1
abbrev hi := x.limits.2.2.2.1
abbrev M₀ := x.limits.2.2.2.2
abbrev log := x.2.1
abbrev marks := x.2.2
def order := (black x.n₀ x.view.1.board.2.1).2
def frame := rewind x.n₀ x.d₀ x.N₀ x.H₀ x.lo x.hi x.M₀ x.order.1 x.order.2 x.view
def trail : Nested.Cycle.Receipt F := (x.n₀,x.order.1,x.order.2,x.log)
def next := forward (x.frame,x.marks)
def archive := x.trail.run
def data := (x.next,x.archive,x.order)

structure Charge (x : Dispatch F) (δ t : ℝ) : Prop where
  filed : Filed x.view x.N₀ x.H₀ x.lo x.hi x.M₀
  tax : Pivot.budget δ x.N₀ x.H₀ x.M₀ ≤ t
  width : (x.n₀ : ℝ) ≤ t
  shape : Fits x.frame x.N₀ x.H₀
  grant : NR15.Flag.Macro.Migrate.cost x.N₀ x.H₀ ≤ t
  rows : x.marks.1 ≤ x.N₀
  log : Nested.Cycle.Cost (Nested.Cycle.Receipt.core x.trail) t

end Dispatch

namespace Dispatch
variable (x : ι → Dispatch F)
    (dt : 0 < δ) (v : ∀ i, Charge (x i) δ (T i))
include v

theorem budget : Budget T := fun i =>
  (NR15.Flag.Macro.Migrate.Limit.pos (v i).shape).trans (v i).grant

theorem order_paid : Paid F x (fun i => (x i).order) T := by
  have b := budget x v
  have p := Paid.input (F:=F) (a:=x) (T:=T)
  have s := p.fst.snd.snd.fst
  exact ((p.fst.fst.pair s.fst.fst.fst.fst.snd.fst).seq
    (paid_black _ _ b (fun i => (v i).width))).snd

include dt

theorem frame_paid : Paid F x (fun i => (x i).frame) T := by
  have p := Paid.input (F:=F) (a:=x) (T:=T)
  have y := p.fst.snd.snd
  have s := p.fst.snd.snd.fst
  have o := order_paid x v
  have a := y.seq (Pivot.paid_view dt (fun i => (v i).filed) (fun i => (v i).tax))
  exact ((p.fst.fst.pair p.fst.snd.fst).pair o).pair
    (s.pair (a.pair s.fst.fst.fst.fst.snd.snd))

set_option maxHeartbeats 900000 in
theorem paid : Paid F x (fun i => (x i).data) T := by
  have b := budget x v
  have p := Paid.input (F:=F) (a:=x) (T:=T)
  have o := order_paid x v
  have f := frame_paid x dt v
  have g := (f.pair p.snd.snd).seq
    ((pay_forward _ _ _ (fun i => (v i).shape) (fun i => (v i).rows)).mono (fun i => (v i).grant))
  have s := (p.fst.fst.pair (o.fst.pair (o.snd.pair p.snd.fst))).seq
    (Nested.Cycle.Receipt.paid _ b (fun i => (v i).log))
  exact g.pair (s.pair o)

end Dispatch
end NR15.Root.Cargo
