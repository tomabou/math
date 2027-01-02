import NR15.Flag.CommonPrice
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
noncomputable section
namespace NR15.Stairs.Common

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

open NR53.Forest NR53.Phase NR15.Flag.StaticCost NR15.Run
open NR53.Snapshot NR53.Substitute.Pool NR15.Boundary
variable {F : Type} [Field F] [DecidableEq F] {n k m j : ℕ}
  {h : Pitch} {t : Stage F} {b : Port.Book F} {y : Bunch F}
  {J K : Selection t.pairs} {S₀ : Selection t.rows}
  {G : Locations t.rows (Ride.tree t b).1 (NR53.Forest.count (Ride.tree t b)+1)}
  {φ : Fin (NR53.Forest.count (Ride.tree t b)+1) → ℕ} 
  {clocks : Mem ℕ} {ι : Type*} {δ : ℝ}


variable {ts : ι → Stage F} {ys : ι → Bunch F} {hs : ι → Pitch}
  {ns ms Bs : ι → ℕ} {bs : ι → Port.Book F} {T : ι → ℝ}


theorem paid_rates (b : Budget T) (p : ∀ i, ((ts i).pairs:ℝ) ≤ T i)
    (bs : ι → Port.Book F) :
    Paid F (fun i => ((ts i).task,bs i)) (fun i => Ride.rates (ts i) (bs i)) T := by
  let Y := (NR53.Input F × TreeData) × Port.Book F
  have a : Fixed F (fun x : Y => x.1.1.1.2) := by circuit
  have e : Fixed F (fun x : Y × ℕ =>
      x.1.1.1.2.2 x.2 - if x.1.2.2.2.1 x.2 then 4 else 0) := by circuit
  exact a.payTab (.int 0) e _ b p

theorem paid_fare (b : Budget T) (p : ∀ i, ((ts i).pairs:ℝ) ≤ T i)
    (hs : ι → Pitch) (ns : ι → ℕ) (ys : ι → Bunch F) (bs : ι → Port.Book F) (ms : ι → ℕ) :
    Paid F (fun i => ((hs i).key,ns i,(ts i).task,ys i,bs i,ms i)) (fun i => fare (hs i) (ns i) (ts i) (ys i) (bs i) (ms i)) T := by
  have v := Paid.input (F:=F) (a:=(fun i => ((hs i).key,ns i,(ts i).task,ys i,bs i,ms i))) (T:=T)
  have q := v.snd.snd.fst
  have r := v.snd.snd.snd
  have l := r.snd.fst
  have a := v.fst
  have o := a.snd.snd.snd.snd.snd.snd.snd
  have y := r.fst.fst
  have rates := (q.pair l).seq (paid_rates b p bs)
  have w := q.fst.fst.pair (rates.pair ((q.snd.fst.pair l.snd.fst).pair l.fst.snd))
  have z := (a.pair ((Fixed.num (F:=F) 1).paid _ b)).thenFixed Pitch.fixed_width b
  have col := v.snd.fst.pair (o.pair q.fst.fst.snd)
  have params := a.fst.pair (a.snd.fst.pair (a.snd.snd.fst.pair ((a.thenFixed Pitch.fixed_b b).pair z)))
  exact (y.fst.pair params).pair ((col.pair z).pair (y.snd.snd.pair (w.pair r.snd.snd)))

end NR15.Stairs.Common

