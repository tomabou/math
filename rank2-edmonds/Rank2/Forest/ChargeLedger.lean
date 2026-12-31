import Rank2.Forest.ChargeSettlement

/-! A scalar multiplier depending only on the supplied algorithms
and the size of the ambient table, common to all configurations
and every interval. This discharges the work hypotheses of the
actual program, including a thick boundary read and a restart. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Finance
open Internal Space Meso Meso.Delay Code Run Circuit Loop
open scoped Classical

variable {m n p c u h d w b i k t v : ℕ} {η D : ℝ}
    {f : Rates} {j : Design m n p} {T : Assets f d m p}


def fixed (f : Rates) :=
  1+enterCoeff+(scanCoeff f+gainCoeff f)+closeCoeff f+winCoeff f+
    (moveCoeff f+settlementCoeff f)+resetCoeff f

def multiplier (f : Rates) (m : ℕ) := fixed f*loss f m^4

theorem mult_pos (f : Rates) (m : ℕ) : 0 < multiplier f m :=
  Nat.mul_pos (by unfold fixed;omega) (pad_zero ..)

theorem cover {x : ℕ} (hx : x ≤ fee f m c t) (h : c ≤ fixed f) :
    x ≤ multiplier f m*t := hx.trans
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h))

theorem replace_le (T : Assets f d m p) (j : Design m n p) :
    Link.replaceW T ≤ multiplier f m*(j.block*j.rate) :=
  cover (replace T j) (Nat.le_add_left ..)

theorem split_window {s : Lane m p} {Q : Scene m p} (b : ℕ) (j : Design m n p) :
    b*window j s Q = drop s.Y Q.Y*unit b j + Q.atReset (j.block*unit b j) := by
  cases Q <;> simp only [window,Scene.atReset,unit] <;> ring

theorem costs (he : f.η ≤ 1) (T : Assets f d m p) (j : Design m n p) :
    Costs (multiplier f m) j T := by
  constructor
  · rw [unit,mul_left_comm]
    exact cover (elevate (opening f j)) (by unfold fixed;omega)
  · intro s hs
    exact cover (early f j hs) (by unfold fixed;omega)
  · intro K _ s C R a q o hs _ _
    exact cover (closed f j hs o) (by unfold fixed;omega)
  · intro K _ s C R a q o g c x y e hs ho
    exact cover (won he hs ho) (by unfold fixed;omega)
  · intro K _ s C R a q o g c x y e Q hs ho hp
    rw [← split_window]
    exact cover (settled he T hs ho hp) (by unfold fixed;omega)

def coefficient (f : Rates) := 3000000*fixed f

theorem balance (f : Rates) (m : ℕ) :
    3000000*multiplier f m ≤ coefficient f*loss f m^8 := by
  rw [multiplier,← mul_assoc]
  exact Nat.mul_le_mul_left _ (pad f m (by decide))

theorem stationary (T : Assets f d m p) (j : Design m n p) (Y Z : Memory m p) :
    Loop.fee (multiplier f m) j T Y (some Z) ≤
      Tariffs.still (coefficient f) f.η m j.block j.rate (drop Y Z) := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ (balance f m))
  have hw := replace_le T j
  unfold Loop.fee
  rw [quota]
  unfold unit static
  ring_nf at hw ⊢
  omega

theorem duration (T : Assets f d m p) (j : Design m n p) :
    Numerical.duration (multiplier f m) j T ≤ Tariffs.phase (coefficient f) f.η m j.rate := by
  refine le_trans ?_ (Nat.mul_le_mul_right j.rate
    (Nat.mul_le_mul_right (Tariffs.logFactor m)
    (Nat.mul_le_mul_right (width m) (balance f m))))
  have hb := Nat.mul_le_mul_right j.rate (outer j)
  have hw := (replace_le T j).trans (Nat.mul_le_mul_left _ hb)
  have hp := j.right.trans (Nat.mul_le_mul_left _
    (Nat.le_mul_of_pos_right _ (positive j) : width m ≤ width m*j.rate))
  have hn := Nat.mul_le_mul_left (multiplier f m)
    (Nat.add_le_add (start_rate j) (le_refl (width m*j.rate)))
  have hu := Nat.mul_le_mul_left (multiplier f m) hb
  have hm := Nat.le_mul_of_pos_left (width m*j.rate) (mult_pos f m)
  have hl := Nat.le_mul_of_pos_right (multiplier f m*(width m*j.rate)) (log_pos m)
  have ht := Nat.mul_le_mul_right (multiplier f m*j.rate) (potential (Memory.empty m p))
  unfold Numerical.duration Loop.fee
  rw [quota]
  unfold unit win
  ring_nf at hw hp hn hu hm hl ht ⊢
  omega

end Rank2.Forest.Epoch.Finance

