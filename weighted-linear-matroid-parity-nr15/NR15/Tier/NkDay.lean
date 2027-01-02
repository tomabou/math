import NR15.Tier.NjDay
import NR15.Tenure.Both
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
variable {F : Type} [Field F] [DecidableEq F] {ι : Type} {δ : ℝ}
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

open NR15.Tenure NR15.Tune NR15.Terrain
variable {a : Design} {w ℓ : ℕ} {solver : Tools F δ}
  [NeZero n] {task : Reprice.Task (Ordinary.Name t.pairs S₀) n}
local notation "X₀" => (Snapshot.chosen (Port.view t b))
local notation "Z₀" => (Snapshot.marks (Port.view t b))
local notation "V₀" => shadow t b K
local notation "h₀" => pitch a t w d
local notation "j₀" => latest (a.P (radius t)) clocks a.d
local notation "T₀" => a.target (radius t) w (latest (a.P (radius t)) clocks a.d)
local notation "B₀" => bid a t w
open NR15.Run
variable {U : Type} {xs : ι → U} {T : ι → ℝ} {Q : ι → ℕ} {ts : ι → Stage F}
  {ws ns ds : ι → ℕ} {cs : ι → Mem ℕ} {ys : ι → Bunch F} {bs : ι → Port.Book F}


open NR15.Root.Solo NR15.Marks
variable {S : ℝ} {stop₀ : Pop.StopPoint F} {out : Direct.Storage F} {y₀ j₁ : Mem Bool}
local notation "Y₀" => oldMark t.pairs y₀
local notation "J₀" => oldMark t.pairs j₁
local notation "pair₀" => choice y y₀ b
local notation "k₀" => distance (Snapshot.chosen (Port.view t b)) (oldMark t.pairs y₀)
local notation "P₀" => a.P (radius t)

variable {e v l r₁ : ℕ} {z₁ : Bunch F} {fast : ℝ}
local notation "permit₀" => Restore.Admitted solver.ex solver.solver δ (pitch a t w d) n
    t.pairs i (a.target (radius t) w (latest (a.P (radius t)) clocks a.d)) (bid a t w)
    (2*(k₀)) (Pop.totalCost (pitch a t w d) i (k₀)) (Prod.fst (Prod.fst b)) j₁ (choice y y₀ b)


theorem hot_bound
    (condition : T₀ < Lookahead.count X₀ J₀ Z₀ → T₀ ≤ l)
    (hot : T₀ < eligible t.pairs b.1.1 j₁ b.2.2.1) : T₀ ≤ l := by
  rw [eligible_eq] at hot
  exact condition hot

theorem double_time
    (reach : i+1 ≤ (j₀)+a.D) (last : (j₀) ≤ i)
    (condition : T₀ < Lookahead.count X₀ J₀ Z₀ → T₀ ≤ l) :
    let c := openedClocks t h₀ i T₀ clocks b j₁
    NR15.Tenure.Fresh P₀ a.d (revise a.d 0 1 c) ∧
    ∀ v, l ≤ v → Spent R (Tail.side R w) P₀ a.d a.D ((P₀)^(j₀)) v clocks (revise a.d 0 1 c) := by
  refine ⟨refreshed last (a.Ppos _) ?_,fun v q => ?_⟩
  · change Restore.effort h₀ t.pairs i T₀ b.1.1 j₁ b.2.2.1 ≤ (h₀).P^i
    unfold Restore.effort; split <;> omega
  apply paid_both rfl (a.Ppos _) (Nat.succ_pos _) last (le_trans (Nat.le_succ i) reach)
  unfold Restore.effort
  split
  next e => exact .inr ⟨le_rfl,(hot_bound condition e).trans q⟩
  exact .inl rfl

theorem charged_retry
    (floor : Floor a t w n d)
    (above : i < a.d) (reach : i+1 ≤ (j₀)+a.D)
    (condition : T₀ < Lookahead.count X₀ J₀ Z₀ → T₀ ≤ l)
    (paid : permit₀)
    (entry : (attempt a t w n d clocks z₁ b).Cleared δ solver.opening solver.constant
      (NR15.Root.Cargo.opening δ (h₀).N (h₀).H ((h₀).width (i+1)) e B₀ (Pop.ceiling h₀ k₀)))
    (location : (attempt a t w n d clocks z₁ b).exit solver.opening =
      (i+1,y,y₀,j₁))
    (quota : Quota a t w j₀ r₁)
    (size : w ≤ 2*v) (act : v*k₀ ≤ r₁) (obs : R*l ≤ r₁) (pool : R*R*e ≤ r₁) :
    Reopened solver a t w n d clocks z₁ b (1024*a.allot δ t r₁) := by
  unfold Reopened
  dsimp only
  rw [location]
  have high : (h₀).far i ≤ (h₀).H := by
    have u := (h₀).sizes (i:=i) above.le
    have b : (h₀).b + 1 ≤ bid a t w := floor.price
    have v : bid a t w ≤ (h₀).H := bid_small
    omega
  refine ⟨?_,⟨above,high,paid,?_⟩⟩
  · intro k u
    obtain ⟨l,v,x⟩ := entry k u
    exact ⟨l,v,x.trans (quota.opening solver.pos solver.small size act above reach pool)⟩
  have f := quota.restore (d:=d) (i:=i) solver.pos solver.small size act above reach _
    (hot_bound condition) obs
  exact f.trans (mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (a.nn solver.pos _) (by positivity)))

end NR15.Anchor
