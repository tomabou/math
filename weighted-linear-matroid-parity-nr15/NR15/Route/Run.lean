import NR15.Route.State
import NR15.Terrain.Daily
import NR15.Flag.StackPays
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

theorem Panel.pass (g : Panel a t s S₀) : Panel a t (s.later c y b) S₀ :=
  ⟨g.floor,g.dim,g.small,g.left⟩

theorem Active.ok (g : Active a t s S₀ K) : (z₀).ok a.n P a.d := ⟨g.phase,g.fresh⟩

theorem Active.window (g : Active a t s S₀ K) (u : Mem ℕ) (i e : ℕ) (hi : i ≤ a.d)
    (flow : Stack.Flow a.d s.y.2.2 u i e) : u i ≤ H*H/4 :=
  flow.window g.safe g.phase (by omega) (during ..) (by omega)

theorem Active.rich (g : Active a t s S₀ K) : cutoff R < (V₀).live.card := g.wide

theorem Active.pos (g : Active a t s S₀ K) : 0 < (V₀).live.card :=
  (Nat.zero_le _).trans_lt g.rich

theorem Active.tiny (g : Active a t s S₀ K) : s.w ≤ 2*(V₀).live.card := g.phase.twice

theorem Active.pending (g : Active a t s S₀ K) :
    Tail.pending (V₀) ≤ 3*(V₀).live.card := g.well.pending g.pos

/-- The bottom-level call may be made at the start of a day or after
a reprice and a dual update.  We require safety only at stack entry zero. -/
theorem Panel.act (p : Tools F δ) (g : Panel a t s S₀)
    {task : Reprice.Task (Ordinary.Name t.pairs S₀) s.n}
    (r : Seat t (λ₀) 0 c task y b K) (bound : y.2.2 0 ≤ H*H/4)
    (fresh : Fresh P a.d c) (pos : 0 < (Port.view t b).live.card) :
    let z := single p t (λ₀) s.n y b
    let ℓ := Anchor.load p t (λ₀) s.n y b
    admitted p t (λ₀) s.n (B₀) y b ∧ ℓ ≤ 2*s.d ∧
    if z.1 then Anchor.Result t (λ₀) c s.n S₀ y b K z.2 ℓ
    else ℓ = 0 ∧ Boundary.Idle t (shadow t b K) := by
  have x := g.floor.toSite
  have af : 0 < (λ₀).a := Nat.mul_pos (Nat.pow_pos (a.Gpos R)) x.pos
  have ff := Pitch.sizes (h:=λ₀) (Nat.zero_le _)
  have z : (λ₀).b+1 ≤ B₀ := x.price
  exact Anchor.act p r g.floor.direct af x.cap (x.enough 0) x.large
    (by omega) bound (pitch_valid ..) fresh pos

def hit (p : Tools F δ) (a : Design) (t : Stage F) (s : Row F) :=
  single p t (pitch a t s.w s.d) s.n s.y s.b

def fee (p : Tools F δ) (a : Design) (t : Stage F) (s : Row F) :=
  Anchor.load p t (pitch a t s.w s.d) s.n s.y s.b

theorem Active.act (p : Tools F δ) (g : Active a t s S₀ K) :
    let z := hit p a t s
    let ℓ := fee p a t s
    admitted p t (λ₀) s.n (B₀) s.y s.b ∧ ℓ ≤ 2*s.d ∧
    if z.1 then Anchor.Result t (λ₀) s.c s.n S₀ s.y s.b K z.2 ℓ
    else ℓ = 0 ∧ Boundary.Idle t (V₀) := by
  obtain ⟨_,r⟩ := g.seat
  exact g.toPanel.act p r (day_bound g.safe g.phase (by omega) (by omega)) g.fresh g.pos


end NR15.Route
