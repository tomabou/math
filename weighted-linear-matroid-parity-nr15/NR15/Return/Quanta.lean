import NR15.Port.Fare

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Port


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Branched.Refill
open NR53.Phys NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR15.Root.Solo NR15.Root.Pivot NR15.Root.Mid NR53.Phase
open NR15.Tier.Study (span radius)
open NR15.Digit NR15.Flag Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {x : Digit.Frame F} {X : t.Snapshot} {n p h m d j k b N H : ℕ}

open NR53.Branched.Restart NR53.Branched.Restitch NR53.Skew
open NR53.Postorder NR53.Postorder.Split NR53.Wedge.Spin.Crop
variable {f g : Refill.File F} {a : Fin m ↪ Fin n} {i j₀ : Fin m}
  {c : Upper (Fin n)} {P Q : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {G K : Form F (Fin n → F)} {s : Fin n → Bool} {π τ χ : Fin n → ℤ}
  {r ρ : Fin n → Fin n} {κ : Replace.Packet F}
  {Z : Set (Fin n)} {z : Shelf F}

namespace Quanta

def load (δ : ℝ) (h l : ℕ) : ℝ := ((Digit.Late.major h:ℕ):ℝ)^δ * (l:ℝ)^6 *
  (↑(h*h*h:ℕ):ℝ)

theorem tier (a : 0 < h) (p : 0 < δ) :
    (Digit.Late.major h:ℝ)^(9/4+δ-1) ≤
      (Digit.Late.major h:ℝ)^δ * (400:ℝ) * (↑(h*h*h:ℕ):ℝ) := by
  let y : ℝ := (Digit.Late.major h:ℝ)
  have z : y = 100*h*h := by unfold y Digit.Late.major;push_cast;ring
  have r : 0 < y := by rw [z];positivity
  have f : y^(1/4:ℝ) ≤ 4*h := by
    rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) (show (0:ℝ)<4 by norm_num),
      ← Real.rpow_mul r.le]
    norm_num
    rw [z]
    have hh : (1:ℝ) ≤ h := by exact_mod_cast a
    have w := pow_le_pow_right₀ hh (show 2 ≤ 4 by decide)
    nlinarith only [w,sq_nonneg (h:ℝ)]
  change y^(9/4+δ-1) ≤ y^δ*400*_
  rw [show 9/4+δ-1 = δ+1+1/4 by ring,Real.rpow_add r,Real.rpow_add r,Real.rpow_one]
  refine (mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ y^δ*y)).trans ?_
  rw [z]
  push_cast
  exact le_of_eq (by ring)

theorem rise {l : ℕ} (a : 0 < h) (b : 1 ≤ l) (p : 0 < δ) (u : δ ≤ 1/2)
    (z : m ≤ 300*l^3*Digit.Late.major h) :
    (m:ℝ)^(9/4+δ-1) ≤ 36000000 * load δ h l := by
  have r : (1:ℝ) ≤ 300*(l:ℝ)^3 := by
    exact_mod_cast (show 1 ≤ 300*l^3 by exact Nat.mul_pos (by decide) (pow_pos b 3))
  have w : (m:ℝ) ≤ 300*(l:ℝ)^3*Digit.Late.major h := by exact_mod_cast z
  apply (Real.rpow_le_rpow (Nat.cast_nonneg _) w (by linarith : 0 ≤ 9/4+δ-1)).trans
  rw [Real.mul_rpow (by positivity) (by positivity)]
  have d := Real.rpow_le_rpow_of_exponent_le r (by linarith : 9/4+δ-1 ≤ (2:ℕ))
  refine (mul_le_mul d (tier a p) (by positivity) (by positivity)).trans ?_
  rw [Real.rpow_natCast]
  unfold load
  exact le_of_eq (by ring)

end Quanta

end NR15.Port
