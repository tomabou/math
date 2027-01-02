import NR15.Anchor.BoardLeave
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Anchor


open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset NR15.Stairs NR15.Root.Cargo
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Substitute.Pool NR15.Boundary NR15.Ride
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j i p r f N : ℕ}
  {V W : t.Snapshot} {X Y Z K J H : Selection t.pairs} {S S₀ : Selection t.rows}
  {b z : Port.Book F} {h : Pitch} {clocks : Mem ℕ} {y : Bunch F} {m : Chart.Marks F}
  {ν : ℤ}
local notation "A" => t.array.matrix
local notation "R" => radius t
local notation "cost₀" => markedCost t.charge V.marks
open NR15.Root.Solo.Relaunch NR15.Payments NR15.Stairs.Gangway
open NR15.Flag.StaticCost NR15.Flag.Lookahead
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
set_option quotPrecheck false
open NR15.Tune NR15.Ages
variable {u : Port.Data F} {a : Design}
  {ts : ι → Stage F} {us : ι → Port.Data F} {vs : ∀ i, (ts i).Snapshot}

open NR15.Spine

theorem valid_port (r : Port.Ready t W S₀ u) : W.valid t.array.matrix t.charge := by
  obtain ⟨q,e⟩ := Port.land r
  rw [← e]
  exact q.prepared.valid

theorem Discharged.ended (q : Discharged t n S₀ V u)
    (v : V.valid t.array.matrix t.charge) :
    Ended t V u := by
  obtain ⟨W,r,s,_⟩ := q
  exact ⟨W,S₀,_,r,s.live.symm,.more (.start v) (Ride.switch s (valid_port r)).step⟩

theorem Discharged.full (q : Discharged t n S₀ V u)
    (dim : n = 2*(t.pairs+S₀.card)) :
    ∃ W, Port.Ready t W S₀ u ∧ Same t V W ∧ W.valid t.array.matrix t.charge ∧
      Port.Ordered u ∧ Port.Monochrome u ∧ Gangway.strongmono u.1.2.2.1.width S₀ u := by
  obtain ⟨W,r,s,o,m,colour⟩ := q
  have width := (Gangway.admit r).2.1.trans dim.symm
  exact ⟨W,r,s,valid_port r,o,m,by rw [width];exact colour⟩

end NR15.Anchor
