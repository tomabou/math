import NR15.Flag.GangView
import NR15.Run.Compile
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
noncomputable section
namespace NR15.Stairs.Gangway

open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Phys
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root NR15.Root.Mid NR15.Root.Pivot NR15.Root.Cargo
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Matrix Module Skew
open scoped Classical symmDiff
open NR15.Root.Solo NR15.Root.Solo.Relaunch NR53.Branched.Rescan.Period
open NR15.Flag NR15.Flag.Macro NR15.Flag.Macro.Migrate NR15.Digit
open NR15.Tenure NR15.Payments NR15.Flag.Lobby
variable {F : Type} [Field F] [DecidableEq F] {n p k r i m j j₀ : ℕ}
  {h : Pitch} {N H a b M : ℕ} {t : Stage F} {X : t.Snapshot} {S₀ : Selection t.rows}
  {L : Port.Book F} {u : Port.Data F} {E clocks : Mem ℕ} {deck : Deck F}
  {ι : Type*} {δ : ℝ} {T : ι → ℝ} {y : Bunch F}


open NR15.Run
variable {rs : ι → ℕ} {ys : ι → Bunch F} {ls : ι → Port.Book F}
  {xs os : ι → Mem Bool} {ds : ι → Chart.Marks F}

theorem paid_rebook (b : Budget T) (size : ∀ i, (rs i:ℝ) ≤ T i) (ys : ι → Bunch F)
    (ls : ι → Port.Book F) (xs os : ι → Mem Bool) (ds : ι → Chart.Marks F) :
    Paid F (fun i => (rs i,ys i,ls i,xs i,os i,ds i))
      (fun i => rebook (rs i) (ys i) (ls i) (xs i) (os i) (ds i)) T := by
  let X := fun i => (rs i,ys i,ls i,xs i,os i,ds i)
  have v := Paid.input (F:=F) (a:=X) (T:=T)
  have y := v.snd.fst
  have l := v.snd.snd.fst
  have q := y.fst.fst.fst
  have o := v.snd.snd.snd
  have u := v.fst.pair (l.fst.snd.pair (q.fst.fst.fst.snd.fst.pair y.fst.snd.snd.fst.snd.snd))
  let Y := ℕ × Mem Bool × Mem Bool × Mem ℕ
  have f : Fixed F (fun x : Y × ℕ =>
      x.1.2.1 x.2 && x.1.2.2.1 (x.1.2.2.2 x.2)) := by circuit
  have k := u.seq ((Fixed.var (F:=F) (X:=Y)).fst.payTab
    (show Fixed F (fun _ : Y => false) by circuit) f _ b size)
  exact (o.fst.pair k).pair (l.snd.fst.pair o.snd)

end NR15.Stairs.Gangway

