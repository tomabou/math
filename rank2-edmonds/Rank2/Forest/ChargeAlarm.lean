import Rank2.Forest.ChargeCurtain

/-! One formula handles a thin activation and the dense restart.
It keeps the width of the terminal basis as a separate parameter
until the final comparison with the tariff. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Finance
open Internal Space Meso Meso.Delay Code Run Circuit Loop
open scoped Classical

variable {m n p c u h d w b i k t v : ℕ} {η D : ℝ}
    {f : Rates} {j : Design m n p} {T : Assets f d m p}


def alarm (m p n w t : ℕ) :=
  matCost (m*2) n 4 +
  (m*(2*n*(4+4)) + (matCost (m*2) 1 w +
    ((0+m*2*(0+4)+t*width n) +
      (Activation.moveW m (w+(n*8+1)) t + Expansion.additionW m p n w)))) +
    Draft.shapeW m w

theorem alarm_le (m p n w t : ℕ) :
    Rebuild.wakeW m p n w t + Draft.shapeW m w ≤ alarm m p n w t := by
  unfold Rebuild.wakeW Expansion.work Expansion.freshW alarm
    Activation.moveW Activation.prepareWork
  have hl : max w (n*8+1) ≤ w+(n*8+1) := max_le (Nat.le_add_right ..) (Nat.le_add_left ..)
  gcongr

def startUp (A C : ℕ) := 1000000*(A+C+1)

theorem alarm_high {M B L : ℕ} (A C : ℕ) (hM : 0 < M) (hB : 0 < B) (hL : Nat.log 2 M + 1 ≤ L) :
    alarm M (4*M) (4*B) (A*B) (C*L*M) ≤ startUp A C*L*(M*B) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hB.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hL
  unfold alarm Activation.moveW Activation.prepareWork Expansion.additionW
    Draft.shapeW Bfs.Device.charge Bfs.Device.depthBound Draft.joinWork Draft.work matCost width startUp
  simp only [Nat.succ_eq_add_one]
  ring_nf
  omega

theorem refill (T : Assets f d m p) :
    T.refill ≤ ⌈f.rebuild⌉₊*loss f m*width m := by
  have hm := width_pos m
  have hc := (Stripe.side_lo (width m) f.η).trans (Nat.cast_le.mpr (slack f m))
  apply Nat.cast_le (α := ℝ) |>.mp
  refine T.rate.trans ?_
  rw [Real.rpow_add (by positivity),Real.rpow_one,mul_comm (width m:ℝ)]
  push_cast
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (Nat.le_ceil _) hc
    (by positivity) (by positivity)) (by positivity)

def screenRate (f : Rates) := access f+4

def alarmCoeff (f : Rates) := startUp (screenRate f) ⌈f.rebuild⌉₊

theorem activate (T : Assets f d m p) (j : Design m n p) (hb : 0 < b)
    (hi : i ≤ 4*b) (hw : w ≤ screenRate f*b) :
    Rebuild.wakeW m p i w T.refill + Draft.shapeW m w ≤
      fee f m (alarmCoeff f) (width m*b) := by
  have hm := width_le m
  have hp := j.right
  have hr := refill T
  refine (alarm_le ..).trans (elevate (le_trans ?_
    (alarm_high (screenRate f) ⌈f.rebuild⌉₊ (width_pos m) hb (by
      unfold loss Tariffs.loss Tariffs.logFactor levels
      omega))))
  unfold alarm Activation.moveW Activation.prepareWork Expansion.additionW
    Draft.shapeW Bfs.Device.charge Bfs.Device.depthBound Draft.joinWork Draft.work matCost
  have hh := width_mono hi
  gcongr

theorem screen_charge (f : Rates) (j : Design m n p) :
    f.charge j ≤ screenRate f*j.block :=
  (charge_le ..).trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))

theorem screen_dense (f : Rates) (m : ℕ) : 4 ≤ screenRate f*width m :=
  (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_right _ (width_pos _))

theorem screen_big (f : Rates) (j : Design m n p) :
    f.charge j ≤ screenRate f*width m :=
  (screen_charge f j).trans (Nat.mul_le_mul_left _ (outer j))

def challengeCoeff (f : Rates) := 10000*(screenRate f+1)

theorem challenge (f : Rates) (m : ℕ) (hb : 0 < b) (hi : i ≤ 4*b) (hw : w ≤ screenRate f*b) :
    m*Challenge.bill i w ≤ fee f m (challengeCoeff f) (width m*b) := by
  refine lower f m ?_
  calc
    _ ≤ width m*Challenge.bill (4*b) (screenRate f*b) := by
      have hm := width_le m
      unfold Challenge.bill Draft.work
      gcongr
    _ ≤ _ := by
      unfold Challenge.bill Draft.work challengeCoeff
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
      simp only [Nat.succ_eq_add_one]
      ring_nf
      omega

end Rank2.Forest.Epoch.Finance

