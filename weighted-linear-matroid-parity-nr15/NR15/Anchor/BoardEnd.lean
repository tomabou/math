import NR15.Anchor.BoardSeal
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

theorem departure (a : Tools F δ) (q : Well t b K) (s : Seat t h 0 clocks task y b K)
    (permit : Pop.Permit h n t.pairs t.rows B clocks y)
    (dim : n = 2*(t.pairs+S₀.card)) (ht : h.rows ≤ 2*t.rows)
    (small : h.rows ≤ n) (big : S₀.card ≤ h.rows) :
    let p := home t h n y b
    let o := p.exit a.opening
    let d := distance (Port.view t b).chosen (oldMark t.pairs o.2.2.1)
    ∃ e, Stack.Flow h.d y.2.2 o.2.1.2.2 (h.d+1) e ∧
      p.Cleared δ a.opening a.constant (opening δ h.N h.H h.H e B (Pop.ceiling h d)) ∧
      d ≤ (h.d+1)*h.rows ∧
      Unloading n t.pairs h.N h.H h.a h.b o.2.1.1.1 ∧
      Discharged t n S₀ (V₀) (finish a t h n y b) := by
  have u := s.balance
  dsimp only at u
  obtain ⟨e,_,flow,charge,le,task',v⟩ := Pop.commit (x:=b.1.1) (z:=b.2.2.1)
    (j:=h.d+1) (f:=0) (t:=0) u permit a.pos a.small a.double le_rfl
  let o := (home t h n y b).exit a.opening
  exact ⟨e,flow,charge,le,seal_board (x:=o.2.2.1) q v dim ht small big⟩

end NR15.Anchor
