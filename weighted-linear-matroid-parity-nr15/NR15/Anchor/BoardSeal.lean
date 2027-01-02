import NR15.Anchor.BoardClear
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
  {t : Stage F} {n d q k j i p r f u : ℕ}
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
variable [NeZero n] {task : Reprice.Task (Ordinary.Name t.pairs S₀) n}
  {a : Tools F δ} {x : Mem Bool} {B : ℕ}
local notation "V₀" => shadow t b K
local notation "mask₀" => oldMark t.pairs x

def Discharged (t : Stage F) (n : ℕ) (S₀ : Selection t.rows) (V : t.Snapshot)
    (u : Port.Data F) :=
  ∃ W : t.Snapshot, Port.Ready t W S₀ u ∧ Same t V W ∧ Port.Ordered u ∧
    Port.Monochrome u ∧ Gangway.strongmono n S₀ u

theorem seal_board (q : Well t b K)
    (u : Settled h (h.d+1) clocks task A (markedCost t.charge (V₀).marks)
      (V₀).dual (mask₀) (V₀).live y b.2.2.2 (2*(V₀).amount t.charge))
    (dim : n = 2*(t.pairs+S₀.card)) (ht : h.rows ≤ 2*t.rows)
    (small : h.rows ≤ n) (big : S₀.card ≤ h.rows) :
    Unloading n t.pairs h.N h.H h.a h.b y.1.1 ∧
    Discharged t n S₀ (V₀) (Gangway.endAt n t.pairs h.N h.H h.a y (insertMark b x)) := by
  obtain ⟨s,w⟩ := healthy (x:=x) q u
  obtain ⟨l,r,o,c⟩ := Gangway.arrive (L:=insertMark b x) (X:=shadow t b (mask₀)) u.crew
    rfl w.prepared w.simple dim ht
  exact ⟨l,_,r,s,o,c,Gangway.strong_end u.crew small big⟩

end NR15.Anchor
