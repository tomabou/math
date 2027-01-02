import NR15.Route.Bridge
import NR15.Route.Replant
import NR15.Flag.RouteGood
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


open NR15.Stairs.Gangway

def doneAt (p : Tools F δ) (a : Design) (t : Stage F) (u : Port.Data F) (s r : Row F) :=
  if s.age + 1 ≤ s.w/4 then hot u r else start a t (port p a t r)

def restartAt (p : Tools F δ) (a : Design) (t : Stage F) (s : Row F) :=
  start a t (exception_exit p a t s)

def work (p : Tools F δ) (a : Design) (t : Stage F) (u : Port.Data F) (s : Row F) : Data F :=
  if (hit p a t s).1 then doneAt p a t u s (quick p a t s)
  else if Boundary.special t s.b then restartAt p a t s
  else doneAt p a t u s (retryDay p a t s)

def Leaves (p : Tools F δ) (a : Design) (t : Stage F) (s : Row F) :=
  Leaving p a t s.w s.n s.d s.y s.b

def Ends (p : Tools F δ) (a : Design) (t : Stage F) (s r : Row F) (m : ℕ) :=
  s.w/4 < s.age+1 → radius t*radius t*radius t ≤ m ∧ Leaves p a t r ∧
    ∃ W, Startable a t W (port p a t r)

def SpecialEnd (p : Tools F δ) (a : Design) (t : Stage F) (s : Row F) (m : ℕ) :=
  radius t*radius t*radius t ≤ m ∧ Exceptional p a t s ∧
    ∃ W, Startable a t W (exception_exit p a t s)

structure Allowed (p : Tools F δ) (a : Design) (t : Stage F) (s : Row F) (m : ℕ) : Prop where
  test : Tested p a t s m
  win : (hit p a t s).1 = true → Ends p a t s (quick p a t s) m
  special : (hit p a t s).1 = false → Boundary.special t s.b = true → SpecialEnd p a t s m
  again : (hit p a t s).1 = false → Boundary.special t s.b = false →
    Retried p a t s m ∧ Ends p a t s (retryDay p a t s) m


end NR15.Route
