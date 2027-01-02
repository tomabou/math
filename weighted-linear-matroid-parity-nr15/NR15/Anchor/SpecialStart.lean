import NR15.Anchor.BoardEnd
import NR15.Flag.ActivateFee
import NR15.Port.Monochrome
import NR15.Boundary.Turn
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

theorem special_retry (age : Age t N 1 i V V.marks) (idle : Boundary.Idle t V)
    (dis : Discharged t n S₀ V u) (test : Boundary.special t u.2 = true) :
    Boundary.Retry t V u N := by
  obtain ⟨W,e,s,_⟩ := dis
  exact ⟨⟨W,S₀,e,s,s.idle idle⟩,age.tiny,test⟩

theorem special_result (p : 0 < δ) (g : Boundary.Retry t V u N) :
    let W := Boundary.current p t u
    let v := Boundary.refresh p t u
    Boundary.Drop t V W ∧ Port.Ready t W W.live v ∧ Port.Ordered v ∧
      Port.Monochrome v ∧ Gangway.strongmono v.1.2.2.1.width W.live v := by
  obtain ⟨e,dr⟩ := g.ends p
  obtain ⟨nz,dim,_⟩ := Gangway.admit e.ready
  have strong := Gangway.issued e.ready dim
  obtain ⟨U,Y,r,_,idle⟩ := g.commit
  have m := Port.start_color (Boundary.trimmed p (idle.frame p r))
  exact ⟨dr,e.ready,e.sorted,m,strong⟩

theorem special_finish (q : Tools F δ) (h : Pitch) (t : Stage F)
    (n : ℕ) (y : Bunch F) (b : Port.Book F) :
    Boundary.special t (finish q t h n y b).2 = Boundary.special t b := rfl

end NR15.Anchor
