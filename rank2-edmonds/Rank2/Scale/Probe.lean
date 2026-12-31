import Rank2.Scale.Basic
/-! Cost of one query, then of both axes at the cutoff k². -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Improve
open History
variable {m n p k w E j d q : ℕ} {c : Pack} {a : Gear d m k} {δ ε Z : ℝ}

namespace Scale
local notation "M" => (width m : ℝ)
local notation "R" => (k : ℝ)
local notation "U" => burden m k

variable (hs : Scale c δ m k w Z)
include hs


theorem depth_le : (Lens.depth m:ℝ) ≤ Z := by
  simpa [Lens.depth,Keys.Tree.limit,Line,mul_comm,add_comm,add_left_comm,add_assoc]
    using (show (Nat.log 2 (2*m):ℝ)+1+1 ≤ Z by linarith only [hs.depth])

theorem probe (hq : q ≤ slots k) :
    Lens.price c.read q ≤ 101*Z^2*(width q:ℝ)^3 := by
  have hh : 6+(Nat.log 2 q:ℝ) ≤ Z :=
    le_trans (add_le_add le_rfl (Nat.cast_le.mpr (Nat.log_mono_right hq))) hs.log
  have hu := mul_le_mul hs.read_le hh (by positivity) hs.nonneg
  unfold Lens.price
  exact mul_le_mul_of_nonneg_right (by linarith only [hu,hs.one_mul 2]) (by positivity)

theorem probe_small :
    Lens.price c.read (k^2) ≤ 808*Z^2*R^6 := by
  refine (hs.probe (slots_ge hs.pos)).trans ?_
  calc
    _ ≤ 101*Z^2*(2*R^2)^3 := by gcongr;exact hs.square
    _ = _ := by ring

theorem probe_full :
    Lens.price c.read (slots k) ≤ 27737125*Z^2*R^12 := by
  refine (hs.probe le_rfl).trans ?_
  calc
    _ ≤ 101*Z^2*(65*R^4)^3 := by gcongr;exact hs.slotWidth
    _ = _ := by ring

theorem find :
    (Lens.findW m (k^2) (2*k^2):ℝ) ≤ 1564*Z^2*R^6 := by
  have hz := hs.nonneg
  have hx : 2*R^2+1 ≤ 3*R^2 := by linarith only [hs.one_k 2]
  have h₁ : 1 ≤ Nat.log 2 (slots k) := by
    apply Nat.le_log_of_pow_le (by decide)
    have hh : 1 ≤ k^4 := pow_pos hs.pos _
    unfold slots;omega
  have h₆ : (7:ℝ) ≤ Z := by
    linarith only [hs.log,show (1:ℝ) ≤ Nat.log 2 (slots k) by exact_mod_cast h₁]
  have hu := mul_le_mul h₆ (hs.one_k 2) (by norm_num) hz
  have hv : 14 ≤ 2*Z*R^2 := by linarith only [hu]
  unfold Lens.findW
  push_cast
  calc
    _ ≤ 2*R^2*(2*Z*R^2+260*Z*(3*R^2)) := by gcongr;exact hs.depth_le
    _ = 1564*Z*R^4 := by ring
    _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_left (le_self_pow₀ hs.large (by decide)) (by norm_num))
        (hs.rpow 4 6 (by decide)) (by positivity) (by positivity)

theorem budget (d b : ℕ) :
    Round.budget m k (c.r₁ d m k w b) ≤ 10000*Z^2*R^6 := by
  have hu := mul_le_mul (hs.one_mul 2) (hs.rpow 2 6 (by decide)) (by positivity) (by positivity)
  have hp : (Layout.Seat.stipend (k^2):ℝ) ≤ 57 * R^6 := by
    unfold Layout.Seat.stipend Layout.Seat.allowance Layout.Seat.time
    push_cast
    linarith only [hs.rpow 2 6 (by decide),hs.rpow 4 6 (by decide)]
  have hq := hp.trans (mul_le_mul_of_nonneg_right
    (show (57:ℝ) ≤ 57 * Z^2 by linarith only [hs.one_mul 2]) (by positivity))
  have he : (Lens.extraW (k^2) (2*k^2):ℝ) ≤ 348 * R^6 := by
    unfold Lens.extraW Lens.limitW
    push_cast
    linarith only [hs.rpow 2 6 (by decide),hs.rpow 4 6 (by decide)]
  have hf := he.trans (mul_le_mul_of_nonneg_right
    (show (348:ℝ) ≤ 348 * Z^2 by linarith only [hs.one_mul 2]) (by positivity))
  have hg := mul_le_mul (hs.one_mul 2) (hs.one_k 6) (by positivity) (by positivity)
  dsimp only [Round.budget,Round.running,Round.price,Pack.r₁]
  push_cast
  linarith only [hs.probe_small,hs.find,hu,hq,hf,hg,show 0 ≤ Z^2*R^6 by positivity]

end Scale
end Rank2.Local.Improve
