import NR15.Root.MdTransit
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

namespace Shipment
variable (x : ι → Shipment F)
    (dt : 0 < δ) (v : ∀ i, Charge (x i) δ (T i))

include v

theorem budget : Budget T := fun i =>
  (NR15.Flag.Macro.Migrate.Limit.pos (v i).shape).trans (v i).grant

theorem order_paid : Paid F x (fun i => (x i).order) T := by
  have b := budget x v
  have p := Paid.input (F:=F) (a:=x) (T:=T)
  exact (p.fst.fst.pair (p.snd.fst.pair
    (p.fst.snd.snd.fst.fst.snd.snd.pair p.snd.snd.fst))).seq
    (paid_thaw _ _ _ _ _ b (fun i => (v i).width))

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
  have q := p.snd.snd.fst
  have o := order_paid x v
  have f := frame_paid x dt v
  have g := f.seq ((pay_backward _ _ _ (fun i => (v i).shape)).mono (fun i => (v i).grant))
  have w := (f.pair p.snd.snd.snd.snd).seq
    ((pay_side _ _ _ (fun i => (v i).shape) (fun i => (v i).rows)).mono (fun i => (v i).grant))
  have s := (p.fst.fst.pair (o.fst.pair (o.snd.pair p.snd.snd.snd.fst))).seq
    (Nested.Cycle.Receipt.paid _ b (fun i => (v i).log))
  have t := (p.fst.fst.pair (q.fst.pair (q.snd.pair o))).seq
    (paid_compose _ _ _ _ _ b (fun i => (v i).width))
  exact ((g.fst.pair g.snd.fst).pair s).pair (w.pair (o.pair t))

end Shipment
end NR15.Root.Cargo
