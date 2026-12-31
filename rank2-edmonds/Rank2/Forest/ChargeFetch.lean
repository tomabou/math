import Rank2.Forest.ChargePrice

/-! A common factor for all the remaining estimates and the
rates of thin reads and full materializations. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Finance
open Internal Space Meso Meso.Delay Code Run Circuit Loop
open scoped Classical

variable {m n p c u h d w b i k t v : ℕ} {η D : ℝ}
    {f : Rates} {j : Design m n p} {T : Assets f d m p}


def fee (f : Rates) (m a t : ℕ) := a*loss f m^4*t

theorem join {x y X Y : ℕ} (hx : x ≤ fee f m c X) (hy : y ≤ fee f m d Y)
    (h : X ≤ t) (g : Y ≤ t) : x+y ≤ fee f m (c+d) t := by
  unfold fee at *
  rw [add_mul,add_mul]
  exact Nat.add_le_add (hx.trans (Nat.mul_le_mul_left _ h)) (hy.trans (Nat.mul_le_mul_left _ g))

theorem plus {x y : ℕ} (hx : x ≤ fee f m c t) (hy : y ≤ fee f m d t) :
    x+y ≤ fee f m (c+d) t := join hx hy le_rfl le_rfl

theorem reduce {x : ℕ} (hx : x ≤ fee f m c i) (h : i ≤ t) :
    x ≤ fee f m c t := hx.trans (Nat.mul_le_mul_left _ h)

theorem amplify {x : ℕ} (hx : x ≤ fee f m c i) (h : i ≤ k*t) :
    x ≤ fee f m (k*c) t := by
  refine (reduce hx h).trans_eq ?_
  unfold fee;ring

theorem lower (f : Rates) (m : ℕ) {x : ℕ} (hx : x ≤ c*t) :
    x ≤ fee f m c t :=
  hx.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pad_zero ..)))

theorem lower_one (f : Rates) (m : ℕ) {x : ℕ} (hx : x ≤ t) :
    x ≤ fee f m 1 t := lower f m (by simpa)

theorem elevate {x : ℕ} (hx : x ≤ c*loss f m*t) :
    x ≤ fee f m c t := hx.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (pad_one _ _ (by decide : 1 ≤ 4))))

theorem scale {x : ℕ} (hx : x ≤ fee f m c t) (k : ℕ) :
    k*x ≤ fee f m (k*c) t := (Nat.mul_le_mul_left k hx).trans_eq (by unfold fee;ring)

theorem base_gap (j : Design m n p) : width m ≤ j.gap*j.rate :=
  (base j).trans (Nat.le_mul_of_pos_left _ j.terms.pos)

theorem fetch_raw (j : Design m n p) (t : ℕ) :
    Stripe.steps j.step t*j.w ≤ (j.gap+t)*j.rate := by
  have h₁ := j.terms.first
  have h₂ := (Nat.mul_le_mul_left (t/j.step)
    (h₁.trans (Nat.mul_le_mul_right j.rate j.terms.band)))
  rw [← mul_assoc] at h₂
  rw [Stripe.steps,add_comm _ 1,add_mul,one_mul,add_mul]
  exact Nat.add_le_add h₁ (h₂.trans (Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)))

theorem fetch (f : Rates) (j : Design m n p) (t : ℕ) :
    f.costAt j t ≤ f.c*((j.gap+t)*j.rate) := by
  unfold Rates.costAt getW
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (fetch_raw ..)

theorem full (f : Rates) (j : Design m n p) (t : ℕ) :
    f.fullW j t ≤ f.c*((j.block+t)*j.rate) := by
  unfold Rates.fullW applyW
  rw [mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  rw [Stripe.steps,add_comm _ 1,add_mul,one_mul,add_mul]
  apply Nat.add_le_add j.terms.second
  have h := Nat.mul_le_mul_left (t/j.block) j.terms.second
  rw [← mul_assoc] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..))

theorem full_zero (f : Rates) (j : Design m n p) :
    f.fullW j 0 ≤ fee f m f.c (j.block*j.rate) := by
  simpa using lower f m (full f j 0)

def answerCoeff := 1000000000*(1+Internal.cap Micro.evaluate)

theorem answers (m w : ℕ) :
    m*(w+2)+Ballot.respondW m w ≤ answerCoeff*(m*(w+2)) := by
  unfold Ballot.respondW Badge.wakeW Micro.facingW Micro.attemptW Micro.trialW
    Micro.readW matCost answerCoeff
  generalize Internal.cap Micro.evaluate = k
  ring_nf
  omega

theorem ballots (f : Rates) (j : Design m n p) :
    m*(f.charge j+2)+Ballot.respondW m (f.charge j) ≤
      fee f m (answerCoeff*access f) (j.gap*j.rate) := by
  refine lower f m ((answers ..).trans ?_)
  calc
    _ ≤ answerCoeff*(width m*(access f*j.block)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (width_le _) (charge ..))
    _ = answerCoeff*access f*(width m*j.block) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ j.terms.scan

end Rank2.Forest.Epoch.Finance

