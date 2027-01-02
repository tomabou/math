import NR15.Route.Bridge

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
local notation "V₁" => shadow t b J
local notation "X₁" => (Port.view t b).chosen
local notation "k₁" => distance (Port.view t s.b).chosen (Port.view t b).chosen
local notation "l₁" => distance (shadow t s.b K).marks (Port.view t b).marks
local notation "b₀" => bridge p a t s
local notation "z₁" => slide p a t s
local notation "s₁" => middle p a t s
local notation "c₁" => revise a.d 0 1 (bridge p a t s).2.1
local notation "r₁" => s.replace c y b

/-- Properties at the boundary between the common dual update and
the repeated bottom-level search. -/
structure Walked (p : Tools F δ) (a : Design) (t : Stage F) (s : Row F)
    (S₀ : Selection t.rows) (K : Selection t.pairs)
    (c : Mem ℕ) (y : Bunch F) (b : Port.Book F) (J : Selection t.pairs) (e : ℕ) : Prop where
  well : Well t b J
  seat : ∃ task : Reprice.Task (Ordinary.Name t.pairs S₀) s.n,
    Seat t (pitch a t s.w s.d) 0 c task y b J
  flow : Stack.Flow a.d s.y.2.2 y.2.2 a.d e
  fresh : Fresh (a.P (radius t)) a.d c
  spent : ∀ l, distance (shadow t s.b K).marks (Port.view t b).marks ≤ l →
    Spent (radius t) (side (radius t) s.w) (a.P (radius t)) a.d a.D
      (a.P (radius t)^index a t s) l s.c c
  cost : ∀ k l m, distance (Port.view t s.b).chosen (Port.view t b).chosen ≤ k →
    distance (shadow t s.b K).marks (Port.view t b).marks ≤ l →
    Budgeted a t s k l (index a t s) e m → Crossed p a t s m
  path : ∃ W L u v,
    Opened t (a.f (radius t)) (shadow t s.b K) (Port.view t s.b).chosen
      (Port.view t b).chosen W L (a.P (radius t)^index a t s) ∧
    Tail.Shift t.array.matrix t.charge (observed W L) (shadow t b J) u v ∧
    (Boundary.Idle t (shadow t b J) →
      (shadow t b J).vertices < (shadow t s.b K).vertices ∨
        Tail.cap (radius t) (shadow t s.b K).live.card ≤ u)

end NR15.Route
