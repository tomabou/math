import NR15.Anchor.SpecialCost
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

theorem paced_special (ok : a.Ready δ)
    (g : ∀ i, Boundary.Retry (ts i) (vs i) (us i) a.n) :
    Paced F (fun i => Engine.packet (ts i) (us i))
      (fun i => Boundary.refresh ok.pos (ts i) (us i))
      (fun i => Gangway.fullPay a δ (ts i)) (fun i => (ts i).limit 1) :=
  (Boundary.run_full ok.pos ok.small g).mono (fun _ => special_cost a ok.pos _)

theorem test_cost (a : Design) (p : 0 < δ) (h : δ ≤ 1)
    (t : Stage F) {m : ℕ} (le : radius t * radius t ≤ m) :
    Boundary.toll t ≤ a.allot δ t m := by
  have q : (span t:ℝ) ≤ a.payrate δ t := by
    have x : 1 ≤ (a.G (radius t):ℝ) := by exact_mod_cast a.Gpos _
    refine le_trans ?_ (a.allotted p h)
    refine le_trans (Nat.cast_le.mpr ?_)
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ x))
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 100)).trans a.spare
  rw [Boundary.toll,mul_assoc,Nat.cast_mul]
  exact mul_le_mul q (Nat.cast_le.mpr le) (Nat.cast_nonneg _) (a.nn p t)

theorem paid_test {bs : ι → Port.Book F} {ms : ι → ℕ}
    (a : Design) (p : 0 < δ) (h : δ ≤ 1)
    (le : ∀ i, radius (ts i) * radius (ts i) ≤ ms i) :
    Paid F (fun i => Engine.packet (ts i) (bs i))
      (fun i => Boundary.special (ts i) (bs i))
      (fun i => a.allot δ (ts i) (ms i)) :=
  (Boundary.paid_special ts bs).mono (fun i => test_cost a p h _ (le i))

end NR15.Anchor
