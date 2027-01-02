import NR15.Flag.ActivateFee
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


open NR15.Terrain NR15.Tune NR15.Ages NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (radius span)
variable {a : Design} {w d : ℕ}


open NR15.Flag.StaticCost NR15.Run
variable {ts : ι → Stage F} {ws ns ds : ι → ℕ} {us : ι → Port.Data F}

theorem paced_enter (Q : ι → ℕ) (dt : 0 < δ) (le : δ ≤ 1)
    (ready : ∀ i, Enabled a (ts i) (ws i) (us i)) :
    Paced F (fun i => Engine.packet (ts i) (ws i,us i))
      (fun i => enter a (ts i) (ws i) (us i))
      (fun i => fullPay a δ (ts i)) Q := by
  let X := fun i => Engine.packet (ts i) (ws i,us i)
  let T₀ := fun i => fullPay a δ (ts i)
  have b : Budget T₀ := fun i => pay_one _ _ dt le
  have x := Paced.input (F:=F) (a:=X) (T:=T₀) (Q:=Q)
  have r := x.snd
  have l (i) : (radius (ts i):ℝ) ≤ T₀ i := payR _ _ dt le
  have w := x.fst.snd.fst
  have u := x.fst.snd.snd
  have p := x.fst.fst.fst.fst
  have n := u.fst.snd.snd.fst.fst.fst.fst.fst
  have s : Paced F X (fun i => span (ts i)) T₀ Q :=
    p.thenFixed ((Fixed.num 20).times (Fixed.right.inc .left)) b
  have N := a.compute_N b l r s
  have H := a.compute_H b l r
  have A := a.compute_a b l r w
  have B := a.compute_b b l r w
  have st := (n.pair (p.fst.pair (N.pair (H.pair (A.pair (B.pair u)))))).thenPaid
    ((paid_begin (fun i => (ready i).clear) dt (fun i => a.b (radius (ts i)) (ws i))).mono
      (U:=T₀) (fun i => a.full_cost dt le _))
  have key := compute_pitch a b l r w s st.fst
  have d := ((Fixed.num (F:=F) (a.d+1)).paid X b).paced Q
  have y := key.pair (d.pair (n.pair (p.snd.pair (p.fst.pair (st.snd.pair d)))))
  have k := Lift.paid_down (B:=fun _ => 0) (d:=a.d) b (fun i => payD a (ts i) dt le) dt
    (fun i => (ready i).ready) (fun i => (ready i).clear.span) (fun _ => le_refl _)
    (fun i _ _ => pay_width (ready i).floor.toSite dt le _ _)
  exact st.fst.pair (y.thenPaid k)

end NR15.Stairs.Gangway

