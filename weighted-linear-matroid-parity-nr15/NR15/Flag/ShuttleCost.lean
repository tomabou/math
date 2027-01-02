import NR15.Flag.ShuttleKey
import NR15.Terrain.Bid
import NR15.Tune.Computed
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
noncomputable section
namespace NR15.Terrain
open NR53 NR15.Digit NR15.Stairs NR15.Tune
open NR15.Tier.Study (radius span)
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {Y : Type}
  {x : ι → Y} {ts : ι → Stage F} {ws ds : ι → ℕ} {T : ι → ℝ} {Q : ι → ℕ}
  (a : Design) (b : Budget T) (l : ∀ i, (radius (ts i):ℝ) ≤ T i)
  (r₁ : Paced F x (fun i => radius (ts i)) T Q) (w₁ : Paced F x ws T Q)

include b l r₁ w₁

theorem compute_table (k : ℕ) :
    Paced F x (fun i => tab 0 k (a.M (radius (ts i)) (ws i))) T Q := by
  induction k with
  | zero =>
    have z := ((Fixed.num (F:=F) 0).empty.paid x b).paced Q
    exact z.congr (fun _ => by funext; simp)
  | succ k ih =>
    exact ((ih.pair (a.compute_M b l r₁ w₁ k)).thenFixed
      (Fixed.left.put (.num k) .right) b).congr (fun _ => tab_succ ..)

theorem compute_pitch
    (s₁ : Paced F x (fun i => span (ts i)) T Q) (d₁ : Paced F x ds T Q) :
    Paced F x (fun i => (pitch a (ts i) (ws i) (ds i)).key) T Q := by
  have v := compute_table a b l r₁ w₁ (a.d+1)
  have d := ((Fixed.num (F:=F) a.d).paid x b).paced Q
  exact (a.compute_N b l r₁ s₁).pair ((a.compute_H b l r₁).pair
    ((a.compute_a b l r₁ w₁).pair ((a.compute_P b l r₁).pair
      ((Design.compute_cap b r₁ w₁).pair (d.pair (v.pair d₁))))))

theorem compute_bid : Paced F x (fun i => bid a (ts i) (ws i)) T Q := by
  have y : Fixed F (fun z : ℕ × ℕ => min z.1 z.2) := by circuit
  exact ((a.compute_B b l r₁ w₁).pair (a.compute_H b l r₁)).thenFixed y b

end NR15.Terrain

