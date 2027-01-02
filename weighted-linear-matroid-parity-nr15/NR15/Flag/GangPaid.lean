import NR15.Flag.GangStart
import NR15.Flag.StackFlow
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


open NR15.Flag.StaticCost NR15.Run
variable {ns ms ps Ns Hs as₀ bs : ι → ℕ}
  {us : ι → Port.Data F} {ys : ι → Bunch F}
  {logs : ι → Port.Book F}


theorem paid_begin
    (ok : ∀ i, Clearance (ns i) (ms i) (Ns i) (Hs i) (as₀ i) (us i))
    (dt : 0 < δ) (bs : ι → ℕ) :
    Paid F (fun i => (ns i,ms i,Ns i,Hs i,as₀ i,bs i,us i))
      (fun i => beginAt (ns i) (ms i) (Ns i) (Hs i) (as₀ i) (us i))
      (fun i => envelope δ (Ns i) (Hs i) (Hs i) (Hs i) 0) := by
  let X := fun i => (ns i,ms i,Ns i,Hs i,as₀ i,bs i,us i)
  let T₀ := fun i => envelope δ (Ns i) (Hs i) (Hs i) (Hs i) 0
  have e (i) : StaticCost.cap δ (Ns i) (Hs i) (Hs i) 0 0 ≤ T₀ i :=
    (ok i).bill.envelope_base dt
  have b : Budget T₀ := fun i => ((ok i).bill.bounds dt).one.trans (e i)
  have w (i) : (ns i:ℝ) ≤ T₀ i :=
    (Nat.cast_le.mpr (ok i).span).trans (((ok i).bill.bounds dt).width.trans (e i))
  have r := paid_enroll ok dt bs
  have p := (Paid.input (F:=F) (a:=X) (T:=T₀)).fst
  have u := NR15.Blank.paid p b w
  have q := p.thenFixed fixed_vacant b
  have z := p.thenFixed Stack.fixed_empty b
  exact r.fst.pair ((r.snd.fst.pair (u.pair r.snd.snd)).pair (q.pair z))

theorem paid_end
    (ok : ∀ i, Unloading (ns i) (ps i) (Ns i) (Hs i) (as₀ i) (bs i) (ys i).1.1)
    (dt : 0 < δ) (logs : ι → Port.Book F) :
    Paid F (fun i => (ns i,ps i,Ns i,Hs i,as₀ i,bs i,ys i,logs i))
      (fun i => endAt (ns i) (ps i) (Ns i) (Hs i) (as₀ i) (ys i) (logs i))
      (fun i => envelope δ (Ns i) (Hs i) (Hs i) (Hs i) 0) := by
  let X := fun i => (ns i,ps i,Ns i,Hs i,as₀ i,bs i,ys i,logs i)
  let T₀ := fun i => envelope δ (Ns i) (Hs i) (Hs i) (Hs i) 0
  have r := Paid.input (F:=F) (a:=X) (T:=T₀)
  have u := r.snd.snd
  have v := u.snd.snd
  have y := v.snd.snd
  have z := y.fst.fst.fst.pair (y.fst.fst.snd.snd.pair y.snd)
  have l := v.fst.pair (v.snd.fst.pair z)
  have q := u.fst.pair (u.snd.fst.pair l)
  exact (r.fst.pair (r.snd.fst.pair q)).seq (paid_disembark ok dt (fun i => (ys i).1.2.2) logs)

end NR15.Stairs.Gangway

