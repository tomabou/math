import Rank2.Forest.TariffComplete
import Rank2.OnlineDelay.Contract
import Rank2.UniformMM.Verified
import Rank2.OnlineMatrix.Rate

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineSchedule
open Online Online.Ordinal
open Forest Forest.Stripe MM OnlineRect OAI.LinearAlgebra.MatrixExponent
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {α β x y e ε η : ℝ} {s : Bool} {u r p i j l : ℕ}
    {q z : UniformMM.Config}

def boost : ℕ := 16^10

theorem boosted (hn : 0 < n) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 1/10 ≤ y) :
    8*side n x ≤ side (boost*n) y := by
  have hb : (16:ℝ) ≤ (boost:ℝ)^y := by
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast show 1 ≤ boost by decide) hy)
    unfold boost
    rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  have h : 8*(side n x:ℝ) ≤ (side (boost*n) y:ℝ) := by
    apply le_trans _ (side_lo _ _)
    rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
    have := side_hi hn hx
    apply le_trans _ (mul_le_mul hb (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hn : 1 ≤ (n:ℝ)) hxy) (by positivity) (by positivity))
    linarith
  exact_mod_cast h

theorem count_ops (hw : Budget m b d w) (hi : i ≤ m) (hj : j ≤ b) (hl : l ≤ d) :
    area i j l ≤ 11*w := by
  have h₁ := (Nat.mul_le_mul hi hj).trans hw.outer
  have h₂ := (Nat.mul_le_mul hi hl).trans hw.left
  have h₃ := (Nat.mul_le_mul hl hj).trans hw.right
  have := hw.pos
  have := hi.trans hw.large
  have := hj.trans hw.middle
  have := hl.trans hw.narrow
  unfold area rect
  omega

theorem larger (hw : Envelope m b d w H) (hu : w ≤ u) (hh : H ≤ l) :
    Envelope m b d u l :=
  ⟨hw.toFull.weaken hu hh,hw.pos.trans_le hu,hw.large.trans hu,
    hw.middle.trans hu,hw.narrow.trans hu,hw.outer.trans hu,hw.left.trans hu,hw.right.trans hu⟩

def Strong (q z : UniformMM.Config) (β x e : ℝ) (L : ℕ) :=
  ∀ n : ℕ, 0 < n → ∃ w,
    Envelope (8*n) (8*side n β) (8*side n x) w (L*n) ∧
    Outer ⟨q,boost*n,8*side n x⟩ (8*n) (8*side n β) (8*side n x) w (L*n) ∧
    OnlineRect.Inner ⟨z,boost*n,8*side n x⟩ (8*n) (8*side n β) (8*side n x) w (L*n) ∧
    (w:ℝ) ≤ L*(n:ℝ)^e

end Rank2.OnlineSchedule

