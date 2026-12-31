import Rank2.Scale.Point
/-! Replaying the two short paths and finding the violated equation. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Improve
open History
variable {m n p k w E j d q : ℕ} {c : Pack} {a : Gear d m k} {δ ε Z : ℝ}

namespace Scale
local notation "M" => (width m : ℝ)
local notation "R" => (k : ℝ)
local notation "U" => burden m k


theorem sweep_units (hk : 0 < k) : Sweep.sweepW k ≤ 2000*k^6 := by
  have ht : Sweep.stretch k ≤ 4*k^2 := by
    have hp : 1 ≤ k^2 := pow_pos hk _
    unfold Sweep.stretch;omega
  have hh := Nat.pow_le_pow_right hk (by decide : 2 ≤ 6)
  have hu := Nat.pow_le_pow_right hk (by decide : 4 ≤ 6)
  have hp : 1 ≤ k^6 := pow_pos hk _
  unfold Sweep.sweepW Sweep.fee Sweep.baseW Sweep.firstW Sweep.rowW
  calc
    _ ≤ 2*(5*(4*k^2)+(4*k^2*4+(4*k^2*(4*k^2*(11*(4*k^2)+3)+10)+1))) := by gcongr
    _ ≤ _ := by ring_nf;omega

theorem least_units (hk : 0 < k) : Sweep.leastW k ≤ 5000*k^8 := by
  have ht := sweep_units hk
  have hh := Nat.pow_le_pow_right hk (by decide : 6 ≤ 8)
  have hu := Nat.pow_le_pow_right hk (by decide : 2 ≤ 8)
  unfold Sweep.leastW
  calc
    _ ≤ 2000*k^6+k^2*(2000*k^6+8) := by gcongr
    _ ≤ _ := by ring_nf;omega

theorem bundle_units (hk : 0 < k) :
    Sweep.leastForW k + Layout.Seat.gatherW (packet k) ≤ 5000*k^8 := by
  have hu := sweep_units hk
  have hv := Nat.mul_le_mul_left (k^2) hu
  have h₂ := Nat.pow_le_pow_right hk (by decide : 2 ≤ 8)
  have h₄ := Nat.pow_le_pow_right hk (by decide : 4 ≤ 8)
  have h₆ := Nat.pow_le_pow_right hk (by decide : 6 ≤ 8)
  unfold Sweep.leastForW Sweep.leastW Layout.Seat.gatherW Layout.Seat.time packet
  ring_nf at hv ⊢
  omega

variable (hs : Scale c δ m k w Z)
include hs

theorem seek_mask :
    (Chase.seekW m (Sweep.sweepW k+20):ℝ) + 36*m ≤ 5000*Z*U := by
  have hu : (Sweep.sweepW k:ℝ) ≤ 2000*R^6 := by exact_mod_cast sweep_units hs.pos
  have hd : (Nat.log 2 (2*m):ℝ)+1+1 ≤ Z := by linarith only [hs.depth]
  have hz : 6 ≤ Z := by
    linarith only [hs.log, Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (slots k))]
  have hj : 2*((Sweep.sweepW k:ℝ)+20) ≤ 5000*R^9 := by
    linarith only [hu,hs.rpow 6 9 (by decide),hs.one_k 9]
  have hw := mul_le_mul hd hj (by positivity) hs.nonneg
  have hm : 6036*((m:ℝ)+1) ≤ 5000*Z*((m:ℝ)+1) :=
    mul_le_mul_of_nonneg_right (by linarith only [hz]) (by positivity)
  unfold Chase.seekW Chase.depth burden width
  push_cast
  linarith only [hw,hm]

theorem seek :
    (Chase.seekW m (Sweep.sweepW k+20):ℝ) ≤ 5000*Z*U :=
  (le_add_of_nonneg_right (show 0 ≤ (36:ℝ)*m by positivity)).trans hs.seek_mask

theorem collide_full :
    (Sweep.collideW m k:ℝ) + Layout.Seat.gatherW (packet k) + 36*m ≤ 10000*Z*U := by
  have hl : (Sweep.leastForW k:ℝ) + Layout.Seat.gatherW (packet k) ≤ 5000*R^8 := by
    exact_mod_cast bundle_units hs.pos
  unfold Sweep.collideW
  rw [Nat.cast_add]
  linarith only [hl,hs.seek_mask,hs.small (show 8 ≤ 9 by decide),hs.bigger]

theorem collide_bundle :
    (Sweep.collideW m k:ℝ) + Layout.Seat.gatherW (packet k) ≤ 10000*Z*U :=
  (le_add_of_nonneg_right (show 0 ≤ (36:ℝ)*m by positivity)).trans hs.collide_full

theorem collide : (Sweep.collideW m k:ℝ) ≤ 10000*Z*U :=
  (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hs.collide_bundle

theorem join (d b : ℕ) : (Round.joinW m k (c.r₁ d m k w b):ℝ) ≤ 46000*Z*U := by
  dsimp only [Round.joinW,Round.calculateW,Pack.r₁]
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_ofNat]
  linarith only [hs.point_small,hs.collide_full]

end Scale
end Rank2.Local.Improve
