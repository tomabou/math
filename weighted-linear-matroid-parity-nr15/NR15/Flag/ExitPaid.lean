import NR15.Flag.ExitGate
import NR15.Root.MdPopPace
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


open NR15.Anchor NR15.Ride NR15.Flag.StaticCost NR15.Run
variable {τ : Tools F δ} {K : Selection t.pairs}

variable {ts : ι → Stage F} {ws ns ds : ι → ℕ} {ys : ι → Bunch F} {bs : ι → Port.Book F}

set_option maxHeartbeats 1800000 in
theorem paced_finish (ok : a.Ready δ)
    (v : ∀ i, Leaving τ a (ts i) (ws i) (ns i) (ds i) (ys i) (bs i)) :
    Paced F (fun i => Engine.packet (ts i) (ws i,ns i,ds i,ys i,bs i))
      (fun i => Anchor.finish τ (ts i) (pitch a (ts i) (ws i) (ds i)) (ns i) (ys i) (bs i))
      (fun i => fullPay a δ (ts i)) (fun i => (ts i).limit 1) := by
  let X := fun i => Engine.packet (ts i) (ws i,ns i,ds i,ys i,bs i)
  let T₀ := fun i => fullPay a δ (ts i)
  let Q := fun i => (ts i).limit 1
  let plan := fun i => home (ts i) (pitch a (ts i) (ws i) (ds i)) (ns i) (ys i) (bs i)
  have b : Budget T₀ := fun i => pay_one _ _ τ.pos τ.small
  have x := Paced.input (F:=F) (a:=X) (T:=T₀) (Q:=Q)
  have r := x.snd
  have l (i) : (radius (ts i):ℝ) ≤ T₀ i := payR _ _ τ.pos τ.small
  have w := x.fst.snd.fst
  have n := x.fst.snd.snd.fst
  have d := x.fst.snd.snd.snd.fst
  have y := x.fst.snd.snd.snd.snd.fst
  have z := x.fst.snd.snd.snd.snd.snd
  have p := x.fst.fst.fst.fst
  have s : Paced F X (fun i => span (ts i)) T₀ Q :=
    p.thenFixed ((Fixed.num 20).times (Fixed.right.inc .left)) b
  have key := compute_pitch a b l r w s d
  have B := a.compute_b b l r w
  have j := ((Fixed.num (F:=F) (a.d+1)).paid X b).paced Q
  have u := ((Fixed.num (F:=F) 0).paid X b).paced Q
  have tail := z.fst.fst.pair (z.snd.snd.fst.pair (j.pair (u.pair u)))
  have feed : Paced F X plan T₀ Q :=
    key.pair (n.pair (p.snd.pair (p.fst.pair (y.pair tail))))
  have g := (Pop.March.paced_exit plan τ.pos (fun i => (v i).1) a.d
    (fun _ => le_refl _)).grow (U:=T₀) 3 (fun _ => by norm_num [T₀])
  have out := feed.seq (paced_within (ts:=ts) ok g)
  have book := (out.snd.snd.fst.pair z.fst.snd).pair z.snd
  have params := key.fst.pair (key.snd.fst.pair (key.snd.snd.fst.pair B))
  have stop := B.pair (out.snd.fst.pair book)
  have c := n.pair (p.snd.pair (params.fst.pair (params.snd.fst.pair (params.snd.snd.fst.pair stop))))
  have done := (paid_end (ys:=fun i => ((plan i).exit τ.opening).2.1)
    (fun i => (v i).2) τ.pos (fun i => insertMark (bs i) ((plan i).exit τ.opening).2.2.1)).mono
    (U:=T₀) (fun i => a.full_cost τ.pos τ.small _)
  exact c.thenPaid done

end NR15.Stairs.Gangway

