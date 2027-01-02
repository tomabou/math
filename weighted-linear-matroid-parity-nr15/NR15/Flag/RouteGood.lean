import NR15.Flag.RouteData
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



theorem Startable.test (g : Startable a t V u) :
    cutoff (radius t) < (Port.view t u.2).live.card ↔ (new t V).wide := by
  rw [g.view];rfl

theorem Startable.start (g : Startable a t V u) :
    Good a t (new t V) (Route.start a t u) ∧ logs (Route.start a t u) = Stack.empty := by
  unfold Route.start
  split
  next h =>
    obtain ⟨s,S₀,K,r,z,k,e⟩ := g.born (g.test.mp h)
    rw [r]
    exact ⟨Or.inl ⟨u,s,S₀,K,z,rfl,k⟩,e⟩
  next h =>
    obtain ⟨S₀,r,_⟩ := g.data
    exact ⟨Or.inr ⟨u,mt g.test.mpr h,rfl,V,S₀,_,r,rfl,.start g.valid⟩,rfl⟩

variable {z : Sheet t} {D : Data F}

theorem Good.active (g : Good a t z D) (h : z.ok a.n (a.P (radius t)) a.d)
    (wide : z.wide) :
    ∃ u s S₀ K, z = history t s K ∧ D = hot u s ∧ Active a t s S₀ K := by
  rcases g with ⟨u,s,S₀,K,rfl,rfl,q⟩ | ⟨u,x,_⟩
  · exact ⟨u,s,S₀,K,rfl,rfl,q,h.1,h.2,wide⟩
  exact (x wide).elim

end NR15.Route

