import NR15.Route.Action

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


/-- When the counter window would exceed the top of the stack, close
the current epoch before running the next day. -/
def reset (p : Tools F δ) (a : Design) (t : Stage F) (s : Row F) : Row F :=
  Row.read (birth a t (port p a t s))

def step (p : Tools F δ) (a : Design) (t : Stage F) (u : Port.Data F) (s : Row F) :=
  if index a t s + a.D < a.d then work p a t u s
  else work p a t (port p a t s) (reset p a t s)

structure Score (p : Tools F δ) (a : Design) (t : Stage F) (s : Row F) (m : ℕ) : Prop where
  base : radius t*radius t ≤ m
  stay : index a t s + a.D < a.d → Allowed p a t s m
  close : a.d ≤ index a t s + a.D → radius t*radius t*radius t ≤ m ∧
    Leaves p a t s ∧ CanStart a t (port p a t s) ∧
    (reset p a t s).pack = birth a t (port p a t s) ∧ Allowed p a t (reset p a t s) m


end NR15.Route
