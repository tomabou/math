import NR53.WideLabHiddenFuel
import NR53.RatioChoice
import NR53.RatioPrice
import NR53.TierUnits

/-! Converting the three entry costs into a single rectangular product bound. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge Matrix Bands Phys.Bands.Level Tables
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n r D H d : ℕ} {i j k : Fin n} {x y : Cabinet F} {a : Tables}
  {L G : Set (Fin n)} {s p : Fin n → ℤ} {C C' : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {P : FamilyOut F (Fin n)}
  {u u' : Fin n → Pile F} {T v f : Fin n → Fin n → F} {B : Plate F n}
variable {ι : Type*} {Λ : ι → ℝ} {γ : Fin n → Bool} {δ : ℝ}
namespace Hidden
open Phys.Reader

open Wedge.Spin
variable {α β : Spin.Structure (Fin n)} {P₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {κ : Replace.Packet F} {X : Type} [Fintype X] {τ : Reprice.Task X n}
  {π σ : Fin n → ℤ} {R : Reduce.Peel.State F}

open Repair Repair.Actual Spin.Fold
variable {W M : (Fin n → F) →ₗ[F] (Fin n → F)} {μ : Fin n → Fin n}
  {Q : Fin n → F × F} {G₀ : Matrix (Fin n) (Fin n) F}
  {board : Flip.Board F} {Y : Set (Fin n)}

open Replace.Passage

variable {N U : ℕ} {w : ι → Flip.Board F} {n₀ r₀ : ι → ℕ}
  {y₀ : ι → Cabinet F} {a₀ : ι → Tables}

variable {m ℓ₀ c d₀ : ℕ}

variable {η : ℕ} {η₀ N₀ : ι → ℕ}

def entryFee (δ : ℝ) (η N d : ℕ) : ℝ :=
  N * ((η^12:ℕ):ℝ)^δ * (η:ℝ)^d * (logFactor (200*N):ℝ)^2

theorem plain_rate (δ : ℝ) (p : 0 < η) :
    wideTime (9/4+δ) (η^12) N * (logFactor (200*N):ℝ)^2 = entryFee δ η N 15 := by
  rw [wideTime,entryFee,show 9/4+δ-1 = 5/4+δ by ring,
    Real.rpow_add (by positivity : (0:ℝ) < ↑(η^12:ℕ)),
    Interval.price_eq (i:=15) _ (by norm_num), Nat.cast_pow η 15]
  ring

theorem port_bound (e : 0 < δ) (t : δ ≤ 1/2) (p : 0 < m) :
    reserve δ m N ≤ 10000000000000000 *
      (WideChoice.tariff (9/4+δ) m N * (logFactor (200*N):ℝ)^2) := by
  have two : (2:ℝ) ≤ 9/4+δ := by linarith
  have a := WideChoice.cover (t:=N) p two
  let B := WideChoice.tariff (9/4+δ) m N
  let L := (logFactor (200*N):ℝ)
  have h : ((N*m*logFactor (200*N)^2:ℕ):ℝ) ≤ B*L^2 := by
    simp only [Nat.cast_mul,Nat.cast_pow]
    rw [mul_comm (N:ℝ)]
    exact mul_le_mul_of_nonneg_right a (sq_nonneg _)
  have c : ((216:ℕ):ℝ)^(9/4+δ+1) ≤ 5000000000 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith : 9/4+δ+1 ≤ (4:ℕ))).trans ?_
    rw [Real.rpow_natCast];norm_num
  have v := WideChoice.grow (by decide : 0 < 216)
    (by omega : 16*m ≤ 216*m) (le_refl (216*N)) two
  have j : productRate δ m N * L ≤ 5000000000 * (B*L^2) := by
    rw [← mul_assoc]
    have l : 1 ≤ L := Nat.one_le_cast.mpr (logFactor_pos _)
    exact mul_le_mul (v.trans (mul_le_mul_of_nonneg_right c (WideChoice.nonneg ..)))
      (le_self_pow₀ l (by decide)) (zero_le_one.trans l)
      (mul_nonneg (by norm_num) (WideChoice.nonneg ..))
  change 1000000 * (_ + productRate δ m N * L) ≤ 10000000000000000 * (B*L^2)
  linarith [mul_nonneg (show 0 ≤ B from WideChoice.nonneg ..) (sq_nonneg L)]

end Hidden
end NR53.Branched.Rescan.Period
