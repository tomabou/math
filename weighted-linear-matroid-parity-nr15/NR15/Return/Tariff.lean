import NR15.Return.Quanta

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

def fee (δ : ℝ) (_l n m b : ℕ) :=
  ((logFactor (2*(n+m))+1:ℕ):ℝ)*WideChoice.tariff (9/4+δ) m (n+m) +
    translation n n b

theorem upper {l : ℕ} (h₀ : 0 < n) (h₁ : 1 ≤ l)
    (h₂ : 1 ≤ m) (h₃ : m ≤ 3*n) (h₄ : b+1 ≤ m)
    (h₅ : logFactor (200*n) ≤ l) (p : 0 < δ)
    (z : (m:ℝ)^(9/4+δ-1) ≤ 36000000 * load δ h l) :
    fee δ l n m b ≤ 1000000000 * (load δ h l * l * n) := by
  have a : (((logFactor (2*(n+m))+1:ℕ):ℝ)) ≤ 2*l := by
    have u := (logFactor_mono (by omega : 2*(n+m) ≤ 200*n)).trans h₅
    exact_mod_cast (by omega : logFactor (2*(n+m))+1 ≤ 2*l)
  have e : ((n+m:ℕ):ℝ) ≤ 4*n := by exact_mod_cast (by omega : n+m ≤ 4*n)
  have e₀ : (logFactor n:ℝ) ≤ l :=
    Nat.cast_le.mpr ((logFactor_mono (by omega : n ≤ 200*n)).trans h₅)
  have y : (1:ℝ) ≤ l := Nat.one_le_cast.mpr h₁
  have j : (n:ℝ)+1 ≤ 2*n := by exact_mod_cast (by omega : n+1 ≤ 2*n)
  have k : (n:ℝ)+n+1 ≤ 3*n*l := by
    apply le_trans _ (le_mul_of_one_le_right (by positivity) y)
    exact_mod_cast (by omega : n+n+1 ≤ 3*n)
  have g : (b:ℝ)+1 ≤ 36000000 * load δ h l := by
    apply le_trans _ z
    apply le_trans (show (b:ℝ)+1 ≤ m by exact_mod_cast h₄)
    simpa using Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr h₂ : (1:ℝ) ≤ m)
      (by linarith : (1:ℝ) ≤ 9/4+δ-1)
  have t : WideChoice.tariff (9/4+δ) m (n+m) ≤ 36000000 * load δ h l * (4*n) :=
    (WideChoice.use_plain _ _ _).trans
      (mul_le_mul z e (by positivity) (by unfold load;positivity))
  have q : 0 ≤ load δ h l := by unfold load;positivity
  unfold fee translation
  calc
    _ ≤ 2*l*(36000000 * load δ h l * (4*n)) +
          (36000000 * load δ h l * ((2*n)*l) + 36000000 * load δ h l * (3*n*l)) := by
      refine add_le_add (mul_le_mul a t ?_ (by positivity)) ?_
      · exact WideChoice.nonneg ..
      gcongr
    _ = 468000000*(load δ h l*l*n) := by ring
    _ ≤ _ := by gcongr;norm_num

end Quanta

end NR15.Port
