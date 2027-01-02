import NR15.Flag.FlowFollow
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
noncomputable section
namespace NR15.Stairs.Concourse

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


open NR15.Tune NR15.Terrain NR15.Ride NR15.Anchor NR15.Mid
open NR15.Tier.Study (radius span)
variable {a : Design} {w d i v : ℕ}

variable {ts : ι → Stage F} {ws ns ds is js vs ms : ι → ℕ}
  {bs : ι → Port.Book F} {ys : ι → Bunch F}
  (ok : a.Ready δ)
  (able : ∀ k, Permitted a (ts k) (ws k) (ns k) (ds k) (is k) (ys k) (bs k) (vs k))
  (pay : ∀ k, Quota a (ts k) (ws k) (js k) (ms k))
  (lim : ∀ k, is k+1 ≤ js k+a.D)
set_option quotPrecheck false
local notation "h₁" => fun k => pitch a (ts k) (ws k) (ds k)
local notation "T₁" => fun k => a.allot δ (ts k) (ms k)
local notation "Q₁" => fun k => (ts k).limit 1
local notation "z₁" => fun k => step ((h₁) k) (ts k) (ns k) (is k) (ys k) (bs k) (vs k)
include able ok pay

include lim in
theorem paid_ramp :
    Paid F (fun k => (((h₁) k).key,is k+1,ns k,(ts k).pairs,(ts k).rows,ys k,is k))
      (fun k => ramp ((h₁) k) (ts k) (ns k) (is k) (ys k)) (T₁) := by
  have le : δ ≤ 1 := ok.small.trans (by norm_num)
  refine Lift.paid_down (B:=fun _ => 0) (d:=a.d) (fun k => (pay k).one ok.pos le)
    (fun k => (pay k).limit ok.pos le (Nat.succ_le_succ (able k).above.le))
    ok.pos (fun k => (able k).clear.slope) (fun k => (able k).clear.size.n_le)
    (fun k => (able k).above.le.trans (Nat.le_succ _)) ?_
  intro k l q
  have g := lim k
  have u := (able k).above
  exact (pay k).split ok.pos le (by omega) (by omega) _

theorem paced_gate :
    Paced F (fun k => (((h₁) k).key,ns k,(ts k).task,ramp ((h₁) k) (ts k) (ns k) (is k) (ys k),
      bs k,Tail.cap (radius (ts k)) (vs k))) (z₁) (T₁) (Q₁) := by
  have le : δ ≤ 1 := ok.small.trans (by norm_num)
  have z := Common.paced (fun _ => 0) ok.pos (fun k => (able k).clear.size)
    (fun k => (able k).clear.gate)
  apply (paced_within (ts:=ts) ok z).grow 2
  intro k
  rw [Nat.cast_ofNat]
  exact (pay k).common ok.pos le _

theorem paid_end :
    Paid F (fun k => (((h₁) k).key,(1:ℕ),ns k,(ts k).pairs,(ts k).rows,((z₁) k).1,(1:ℕ)))
      (fun k => Lift.down ((h₁) k) 1 (ns k) (ts k).pairs (ts k).rows ((z₁) k).1 1) (T₁) := by
  have le : δ ≤ 1 := ok.small.trans (by norm_num)
  refine Lift.paid_down (B:=fun _ => 0) (d:=0) (fun k => (pay k).one ok.pos le)
    (fun k => (pay k).limit ok.pos le (show 1 ≤ a.d+1 by omega)) ok.pos
    (fun k => (able k).clear.last) (fun k => (able k).clear.size.n_le)
    (fun _ => le_refl _) ?_
  intro k l q
  have p := a.Dpos
  have u := a.dpos
  exact (pay k).split ok.pos le (by omega) (by omega) _

end NR15.Stairs.Concourse

