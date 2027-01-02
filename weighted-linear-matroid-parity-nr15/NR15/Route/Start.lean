import NR15.Anchor.BoardEnded
import NR15.Flag.ActivatePaid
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
set_option maxHeartbeats 2100000
set_option maxRecDepth 5000

open NR15.Stairs.Gangway
variable {ts : ι → Stage F} {us : ι → Port.Data F} {vs : ∀ i, (ts i).Snapshot}

structure Startable (a : Design) (t : Stage F) (V : t.Snapshot) (u : Port.Data F) : Prop where
  tiny : V.live.card ≤ a.n*radius t
  valid : V.valid t.array.matrix t.charge
  data : ∃ S₀, Port.Ready t V S₀ u ∧ Port.Ordered u ∧ Port.Monochrome u ∧
    Gangway.strongmono u.1.2.2.1.width S₀ u

theorem Startable.initial (g : Initial t V u a.n) : Startable a t V u := by
  obtain ⟨nz,dim,_⟩ := Gangway.admit g.ready
  exact ⟨g.tiny,Anchor.valid_port g.ready,V.live,g.ready,g.sorted,g.monochrome,
    Gangway.issued g.ready dim⟩

theorem Startable.discharge (g : Discharged t n S₀ V u)
    (dim : n = 2*(t.pairs+S₀.card)) (tiny : V.live.card ≤ a.n*radius t) :
    ∃ W, Same t V W ∧ Startable a t W u := by
  obtain ⟨W,r,s,v,o,c,k⟩ := g.full dim
  exact ⟨W,s,by rw [← s.live];exact tiny,v,S₀,r,o,c,k⟩

theorem Startable.view (g : Startable a t V u) : Port.view t u.2 = V := by
  obtain ⟨_,⟨_,_,_,_,_,_,_,_,_,_,_,_,q,_⟩,_⟩ := g.data
  exact q.snapshot

theorem Startable.well (g : Startable a t V u) : Well t u.2 V.chosen := by
  obtain ⟨_,⟨_,_,_,_,_,_,_,_,_,_,_,_,q,_⟩,_⟩ := g.data
  exact ⟨by unfold Ride.shadow;rw [q.snapshot];exact q.prepared,
    by unfold Ride.shadow;rw [q.snapshot];exact q.simple⟩

end NR15.Route
