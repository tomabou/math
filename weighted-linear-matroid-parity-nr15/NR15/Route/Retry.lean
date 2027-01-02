import NR15.Route.Victory
import NR15.Route.Walk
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

theorem through (g : Active a t s S₀ K)
    (h : Walked p a t s S₀ K c y b J e) :
    ∃ K₂ m, Transfer a t s S₀ K (repeatAt p a t (r₁)) K₂ m ∧
      Crossed p a t s m ∧ Tested p a t (r₁) m := by
  cases q : (hit p a t (r₁)).1 with
  | true => exact h.win g q
  | false => exact h.rest g q

theorem retried (high : 2 ≤ a.c) (g : Current a t s S₀ K)
    (q : (hit p a t s).1 = false) (ordinary : Boundary.special t s.b = false) :
    ∃ J m, Transfer a t s S₀ K (retryDay p a t s) J m ∧ Retried p a t s m := by
  obtain ⟨idle,test⟩ := missed g.toActive q
  obtain ⟨J,e,x⟩ := walk p high g idle ordinary
  obtain ⟨K₂,m,tr,cross,last⟩ := through g.toActive x
  exact ⟨K₂,m,tr,test _ _ cross.quota,cross,last⟩

theorem Retried.more (g : Retried p a t s m) (u : m ≤ n) : Retried p a t s n :=
  ⟨g.first.more u,⟨⟨g.crossed.quota.standard.trans u⟩,g.crossed.early,
    g.crossed.openCost.mono (mul_le_mul_of_nonneg_left (a.allot_mono p.pos u) (by norm_num)),
    g.crossed.nextCost⟩,g.last.more u⟩


end NR15.Route
