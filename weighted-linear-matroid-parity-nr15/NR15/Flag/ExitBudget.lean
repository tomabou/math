import NR15.Flag.ExitTotal
import NR15.Root.MdPopSeries
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
noncomputable section
namespace NR15.Terrain
open NR53 NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset NR15.Root NR15.Stairs NR15.Tune NR15.Payments
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {d i j k n e w m : ℕ} {E E₁ : Mem ℕ} {t : Stage F} {a : Design}
local notation "R" => radius t
local notation "G" => a.G (radius t)
local notation "H" => a.H (radius t)
local notation "J" => ((2*(H*H))/(a.a (radius t) w))

open NR15.Root.Cargo NR15.Stairs.Gangway

theorem back_fee (dt : 0 < δ) (le : δ ≤ 1)
    (v : Floor a t w n d) (l : k ≤ (a.d+1)*d)
    (s : Stack.Safe a.d m E) (b : m ≤ w / 4 + 1)
    (x : Stack.Flow a.d E E₁ (a.d+1) e) :
    opening δ (a.N R (span t)) H H e (bid a t w)
      (Pop.ceiling (pitch a t w d) k) ≤ 3*fullPay a δ t :=
  mul_le_mul_of_nonneg_left
    (a.covered dt le (back_total v l (back_age v.toSite s b x))) (by norm_num)

theorem paced_within {X Y : Type} {xs : ι → X} {ys : ι → Y}
    {ts : ι → Stage F} {T : ι → ℝ}
    (v : a.Ready δ)
    (p : Paced F xs ys T (fun i => logFactor (a.N (radius (ts i)) (span (ts i))))) :
    Paced F xs ys T (fun i => (ts i).limit 1) := by
  obtain ⟨P,C,D,h⟩ := p
  refine ⟨P,C,D*multiplier a,fun i q K e r => h i q K e ?_⟩
  rw [mul_assoc] at r
  exact (Nat.mul_le_mul_left _ (delay' v _)).trans r

end NR15.Terrain

