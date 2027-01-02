import NR15.Route.Test
import NR15.Tier.NlDay
import NR15.Flag.FlowPaced
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Route

open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset NR15.Stairs NR15.Root.Cargo NR15.Tune NR15.Terrain NR15.Ride
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Substitute.Pool NR15.Boundary NR15.Anchor NR15.Payments
open NR15.Tenure NR15.Ages NR15.Spine
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j i l m w e : ℕ} {a : Design} {p : Tools F δ}
  {V W : t.Snapshot} {X Y Z K J : Selection t.pairs} {S₀ : Selection t.rows}
  {b : Port.Book F} {h : Pitch} {c : Mem ℕ} {y : Bunch F} {u : Port.Data F}
local notation "R" => radius t
local notation "P" => a.P (radius t)
local notation "H" => a.H (radius t)
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {s r : Row F}
local notation "λ₀" => pitch a t s.w s.d
local notation "V₀" => shadow t s.b K
local notation "X₀" => (Port.view t s.b).chosen
local notation "S₁" => (Port.view t s.b).live
local notation "z₀" => history t s K
local notation "J₀" => index a t s
local notation "B₀" => bid a t s.w


open NR15.Stairs.Concourse

def bridge (p : Tools F δ) (a : Design) (t : Stage F) (s : Row F) :=
  reopen p a t s.w s.n s.d s.c s.y s.b

def slide (p : Tools F δ) (a : Design) (t : Stage F) (s : Row F) :=
  let u := bridge p a t s
  follow a t s.w s.n s.d u.1 u.2.2.1 u.2.2.2 (Port.view t s.b).live.card

def Row.replace (s : Row F) (c : Mem ℕ) (y : Bunch F) (b : Port.Book F) : Row F :=
  {s with c := c, y := y, b := b}

def middle (p : Tools F δ) (a : Design) (t : Stage F) (s : Row F) :=
  let u := slide p a t s
  s.replace (revise a.d 0 1 (bridge p a t s).2.1) u.1 u.2

def repeatAt (p : Tools F δ) (a : Design) (t : Stage F) (r : Row F) : Row F :=
  if (hit p a t r).1 then quick p a t r else r.later r.c r.y r.b

def retryDay (p : Tools F δ) (a : Design) (t : Stage F) (s : Row F) :=
  repeatAt p a t (middle p a t s)

structure Crossed (p : Tools F δ) (a : Design) (t : Stage F) (s : Row F) (m : ℕ) : Prop where
  quota : Quota a t s.w (index a t s) m
  early : (bridge p a t s).1+1 ≤ index a t s+a.D
  openCost : Reopened p a t s.w s.n s.d s.c s.y s.b (1024*a.allot δ t m)
  nextCost : let u := bridge p a t s
             Permitted a t s.w s.n s.d u.1 u.2.2.1 u.2.2.2 (Port.view t s.b).live.card

structure Retried (p : Tools F δ) (a : Design) (t : Stage F) (s : Row F) (m : ℕ) : Prop where
  first : Tested p a t s m
  crossed : Crossed p a t s m
  last : Tested p a t (middle p a t s) m


end NR15.Route
