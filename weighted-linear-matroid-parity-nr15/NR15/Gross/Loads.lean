import NR15.Break.Desk

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bay



open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
open NR15.Pier NR15.Pier.Item NR15.Root.High.Glide
open NR53.Phys.Reader NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched.Rescan.Renew NR53.Wedge NR53.Phase
open NR15.Bay NR53.Repair.Actual.Forest NR53.Phys.Uncut
variable {x : Attempt F c} {Y : Type} {a : I → Y} {T : I → ℝ} {E : I → ℕ}
  {X : I → Attempt F c} {A : ∀ i, Return δ k (X i)}
variable {B : I → Mem ℕ} {U : I → ℕ}

open NR15.Boat NR15.Root.High.Logbook
variable {q : Run x} {a : Return δ k x} {key : Mem ℕ} {fare : ℕ}


open NR15.Shore NR15.Tangent
set_option maxHeartbeats 480000
set_option quotPrecheck false
open NR53.Phys.Bands NR53.Wedge.Spin NR15.Canopy NR53.Branched.Refill

open NR15.Bluff NR15.Jet
local notation "wo" => wide₀ x
local notation "wn" => wide₁ x
local notation "where₀" => tree₀ x
local notation "arr" => peeled x
local notation "pay₀" => Review.tollAt a.q.u.owner a.q.z.hit
local notation "P₀" => Old.area wo (peeled x)
variable {i j : Fin (wide₁ x)} {l : ℕ}

local notation "N₀" => Root.High.wide (t₁ x)
local notation "R₀" => Root.High.high (t₁ x)
local notation "h₁" => NR15.Flag.Aux.Epoch.radius (Root.High.size (t₁ x))
local notation "P₁" => scale₁ x
local notation "cap₁" => (fun i : Fin wn => key i.val)
local notation "g₁" => Prod.fst (Prod.snd (Run.out (Return.q a)))
local notation "h₂" => Prod.fst (Prod.snd (Return.board a))

open NR15.Break
variable {K : Grid F}

local notation "stg" => t₁ x
local notation "dims" => Root.High.size (t₁ x)
local notation "N₁" => total (Root.High.size (t₁ x))
local notation "R₁" => NR15.Flag.Aux.Epoch.rank (Root.High.size (t₁ x))
local notation "L₁" => logFactor (total (Root.High.size (t₁ x)))
local notation "j₁" => turn₁ x
local notation "m₁" => Attempt.count x
local notation "term₀" => NR15.Flag.Aux.Epoch.unit δ k (Root.High.size (t₁ x))
local notation "load₀" => Root.High.Body.load (Attempt.v x)
variable {l : ℕ}

def surcharge (x : Attempt F c) :=
  Current.penalty x.v.scale (Digit.width (s₁ x)) (16*threshold (t₁ x) x.v.j) (2*x.count)

namespace Return
variable (a : Return δ k x)
abbrev ground_load (x : Attempt F c) := Glide.load (t₁ x) (ground x) (turn₁ x)
abbrev final_load := Glide.load stg a.frame j₁
def increment := surcharge x + a.q.fee
def saved_cost := load₀ + a.increment - a.final_load

theorem incoming :
    Balance.load P₁ (Meter.system a.q.entry) ≤ load₀ + surcharge x :=
  (Bay.advance x).2

theorem transport : Balance.load P₁ (Ridge.deck wn (field x)) ≤ load₀ + surcharge x :=
  (Bay.advance x).2

theorem fee_lower : Deposit.extra a.q.z.source ≤ a.q.fee := by
  unfold Run.fee Deposit.cost
  exact ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
end Return

namespace Proof
variable (pf : Proof a key fare)
include pf

theorem prepaid : a.final_load + fare ≤ load₀ + a.increment := by
  rw [Return.increment,←add_assoc]
  exact (Nat.add_le_add_right a.charge fare).trans
    (pf.steps.budget.trans (Nat.add_le_add a.incoming a.fee_lower))

theorem saved : fare ≤ a.saved_cost := by
  have := pf.prepaid
  unfold Return.saved_cost
  omega

theorem balance : a.saved_cost + a.final_load = load₀ + a.increment :=
  Nat.sub_add_cancel ((Nat.le_add_right _ _).trans pf.prepaid)

theorem time (p : 0 ≤ δ) : a.T ≤ term₀ * a.saved_cost + 1 := by
  have u := (Root.High.sized stg).cost p k
  have r : 0 ≤ term₀ := zero_le_one.trans u
  have g := a.time
  unfold Regrade.Duration at g
  have y := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a.charge) r
  have z := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Return.transport (x:=x))) r
  have t := congrArg (fun i : ℕ => term₀ * (i:ℝ)) pf.balance
  unfold Return.increment Return.final_load at t
  push_cast at z t
  linarith only [g,y,z,t]
end Proof


end NR15.Bay
