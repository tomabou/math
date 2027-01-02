import NR15.Flag.FlowPaid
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
set_option maxHeartbeats 1800000 in
theorem paced_follow :
    Paced F (fun k => Engine.packet (ts k) (ws k,ns k,ds k,is k,ys k,bs k,vs k))
      (fun k => follow a (ts k) (ws k) (ns k) (ds k) (is k) (ys k) (bs k) (vs k))
      (T₁) (Q₁) := by
  let X := fun k => Engine.packet (ts k) (ws k,ns k,ds k,is k,ys k,bs k,vs k)
  have le : δ ≤ 1 := ok.small.trans (by norm_num)
  have b : Budget (T₁) := fun k => (pay k).one ok.pos le
  have x := Paced.input (F:=F) (a:=X) (T:=(T₁)) (Q:=(Q₁))
  have r := x.snd
  have l (k) : (radius (ts k):ℝ) ≤ (T₁) k := (pay k).radius_le ok.pos le
  have w := x.fst.snd.fst
  have n := x.fst.snd.snd.fst
  have d := x.fst.snd.snd.snd.fst
  have i := x.fst.snd.snd.snd.snd.fst
  have y := x.fst.snd.snd.snd.snd.snd.fst
  have z := x.fst.snd.snd.snd.snd.snd.snd.fst
  have v := x.fst.snd.snd.snd.snd.snd.snd.snd
  have p := x.fst.fst.fst.fst
  have s : Paced F X (fun k => span (ts k)) (T₁) (Q₁) :=
    p.thenFixed ((Fixed.num 20).times (Fixed.right.inc .left)) b
  have key := compute_pitch a b l r w s d
  have next_i := i.thenFixed (Fixed.var.inc (.num 1)) b
  have a₀ := key.pair (next_i.pair (n.pair (p.snd.pair (p.fst.pair (y.pair i)))))
  have z₀ := a₀.thenPaid (paid_ramp ok able pay lim)
  have a₁ := key.pair (n.pair (x.fst.fst.pair (z₀.pair (z.pair (Design.compute_cap b r v)))))
  have u := a₁.seq (paced_gate ok able pay)
  have one := ((Fixed.num (F:=F) 1).paid X b).paced (Q₁)
  have a₂ := key.pair (one.pair (n.pair (p.snd.pair (p.fst.pair (u.fst.pair one)))))
  exact (a₂.thenPaid (paid_end ok able pay)).pair u.snd.fst

end NR15.Stairs.Concourse

