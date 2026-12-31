import Rank2.Scale.Basic
/-! Cost of numerical witness generation on a small trail and on a
final restriction. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Improve
open History
variable {m n p k w E j d q : ℕ} {c : Pack} {a : Gear d m k} {δ ε Z : ℝ}

namespace Scale
local notation "M" => (width m : ℝ)
local notation "R" => (k : ℝ)
local notation "U" => burden m k


theorem volume (q : ℕ) :
    Lens.loadW q + 4 ≤ 100*width q^3 := by
  unfold Lens.loadW Code.matCost width
  ring_nf;omega

theorem packed_volume (q : ℕ) :
    Layout.Seat.stipend q + Lens.loadW q + 4 + 8*q ≤ 100*width q^3 := by
  unfold Layout.Seat.stipend Layout.Seat.allowance Layout.Seat.time Lens.loadW Code.matCost width
  ring_nf;omega

variable (hs : Scale c δ m k w Z)
include hs

theorem point (q : ℕ) :
    (Lens.pointW m q (c.amount q):ℝ) ≤ 2212*Z*(width q:ℝ)^3+4*m := by
  have hu : (Layout.Seat.stipend q:ℝ)+(Lens.loadW q:ℝ)+4+8*q ≤ 100*(width q:ℝ)^3 := by
    exact_mod_cast packed_volume q
  have hv := mul_le_mul_of_nonneg_right hs.large (show 0 ≤ (width q:ℝ)^3 by positivity)
  have hw := mul_le_mul_of_nonneg_right hs.solve_le (show 0 ≤ (width q:ℝ)^3 by positivity)
  unfold Lens.pointW Lens.basePointW Pack.amount Reach.dim
  push_cast
  linarith only [hu,hv,hw,show 0 ≤ (m:ℝ) by positivity]

theorem point_small :
    (Lens.pointW m (k^2) (c.amount (k^2)):ℝ) ≤ 18000*Z*U := by
  have hz := hs.nonneg
  have h₁ : (width (k^2):ℝ)^3 ≤ 8*U := by
    calc
      _ ≤ (2*R^2)^3 := by gcongr;exact hs.square
      _ = 8*R^6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hs.small (by decide)) (by norm_num)
  have ht := (input m k).trans hs.bigger
  linarith only [hs.point (k^2),ht,mul_le_mul_of_nonneg_left h₁ hz,show 0 ≤ (m:ℝ) by positivity]

theorem point_full :
    (Lens.pointW m (slots k) (c.amount (slots k)):ℝ) ≤
      10^9*Z*R^12+4*m := by
  have hz := hs.nonneg
  have hv := pow_le_pow_left₀ (by positivity) hs.slotWidth 3
  linarith only [hs.point (slots k),mul_le_mul_of_nonneg_left hv hz,
    show 0 ≤ Z*R^12 by positivity]

end Scale
end Rank2.Local.Improve
