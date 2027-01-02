import NR15.Route.Blank
import NR15.Route.Start
import NR15.Route.Birth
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

open NR15.Root.Solo NR15.Root.Solo.Relaunch NR15.Stairs.Gangway
variable {ts : ι → Stage F} {ss rs : ι → Row F} {ms js : ι → ℕ} {bs : ι → Port.Book F}
  {os : ι → Direct.Storage F} {cs : ι → Mem ℕ} {ys : ι → Bunch F}
  {A₀ A₁ : Type} {x : ι → A₀} {v : ι → A₁} {T : ι → ℝ} {Q : ι → ℕ}



abbrev Data (F : Type) := Bool × Port.Data F × Code F

def hot (u : Port.Data F) (s : Row F) : Data F := (true,u,s.pack)

def cold (u : Port.Data F) : Data F := (false,u,blank F)

def logs (x : Data F) : Mem ℕ :=
  if x.1 then x.2.2.2.2.2.2.2.1.2.2 else Stack.empty

@[simp] theorem logs_hot (u : Port.Data F) (s : Row F) : logs (hot u s) = s.y.2.2 := rfl
@[simp] theorem logs_cold (u : Port.Data F) : logs (cold u) = Stack.empty := rfl

def Good (a : Design) (t : Stage F) (z : Sheet t) (x : Data F) : Prop :=
  (∃ u s S₀ K, z = history t s K ∧ x = hot u s ∧ Condition a t s S₀ K) ∨
    (∃ u, ¬z.wide ∧ x = cold u ∧ Ended t z.view u)

def start (a : Design) (t : Stage F) (u : Port.Data F) : Data F :=
  if cutoff (radius t) < (Port.view t u.2).live.card then (true,u,birth a t u) else cold u

end NR15.Route

