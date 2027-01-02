import NR15.Anchor.GlanceStart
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
open NR15.Tenure NR15.Tune NR15.Terrain
variable {a : Design} {w ℓ : ℕ} {solver : Tools F δ}
  [NeZero n] {task : Reprice.Task (Ordinary.Name t.pairs S₀) n}
local notation "X₀" => (Port.view t b).chosen
local notation "Z₀" => (Port.view t b).marks
local notation "V₀" => shadow t b K
local notation "h₀" => pitch a t w d
local notation "j₀" => latest (a.P (radius t)) clocks a.d
local notation "T₀" => a.target (radius t) w (latest (a.P (radius t)) clocks a.d)
local notation "B₀" => bid a t w

theorem glance
    (solver : Tools F δ) (c : 2 ≤ a.c)
    (floor : Floor a t w n d)
    (fresh : Fresh (a.P R) a.d clocks)
    (safe : ∀ (u : Mem ℕ) i e, i ≤ a.d →
      Stack.Flow a.d y.2.2 u i e → u i ≤ a.H R*a.H R/4)
    (s : Seat t (h₀) 0 clocks task y b K)
    (inside : (j₀)+a.D ≤ a.d) :
    let p := attempt a t w n d clocks y b
    let o := p.exit solver.opening
    let J := oldMark t.pairs o.2.2.2
    let Y := oldMark t.pairs o.2.2.1
    ∃ i e, o.1 = i+1 ∧ i < a.d ∧ i+1 ≤ (j₀)+a.D ∧ (j₀) ≤ i ∧
      Stack.Flow a.d y.2.2 o.2.1.2.2 (i+1) e ∧
      p.Cleared δ solver.opening solver.constant
        (opening δ (h₀).N (h₀).H ((h₀).width (i+1)) e (B₀)
          (Pop.ceiling (h₀) (distance X₀ Y))) ∧
      distance X₀ Y ≤ a.upper R ∧ Stable X₀ J Y ∧
      Lookahead.count X₀ Y Z₀ ≤ a.f R * max (T₀) (Lookahead.count X₀ J Z₀) ∧
      Pop.Landing (n:=n) (h₀) i clocks S₀ A (markedCost t.charge Z₀)
        (Port.view t b).dual X₀ J Y (Port.view t b).live b.2.2.2 (2*(V₀).amount t.charge)
        o.2.1 := by
  have state := s.balance
  dsimp only at state
  obtain ⟨i,e,o₁,lo,hi,stop,flow,fee,moved,stable,entry⟩ := Pop.lookahead
    (x:=b.1.1) (z:=b.2.2.1) (j:=(j₀)) (f:=a.f R) (t:=(T₀))
    state (permission floor fresh safe) solver.pos solver.small solver.double
    (floor.toSite.target _) a.Dpos (factor a t) inside (floor.trials c)
  have above : i < a.d := hi.trans_le inside
  have bd : (i+1)*d ≤ a.upper R := (Nat.mul_le_mul_right d
    (Nat.succ_le_succ above.le)).trans (floor.total c)
  exact ⟨i,e,o₁,above,hi,lo,flow,fee,moved.trans bd,stable,stop,entry⟩

end NR15.Anchor
