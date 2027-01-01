import FastLDMI.Global.Cache.Dimensions

/-! # Rectangular matrix supplies for an enlarged index set -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Cache
open Polar Arbor Numeric Scaling
noncomputable section
set_option synthInstance.maxSize 1800

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {V W : Type} [Fintype V] [DecidableEq V]
    {n m i N M R H u a β τ k c b γ δ j : ℕ}
    {F Q : Chart T I K} {X Y : Store (Axes T I) K}
    {L J : Square T I K} {G : Cargo T I K}
    {t : Finset T} {d : Finset I} {α : I → ℤ} {y : Numeric.Face T I K}
    {A : Mat (Axes T I) K} {data : Data T I}



namespace SizePlan
open Delivery
variable {ε : ℝ} {q : Arithmetic ε} {w : Axis V} {d₀ : Label m i}


theorem padded_series {C : ℝ} (c : 0 ≤ C) (p : 0 ≤ ε) :
    Series (fun N => TimeSplit.factor C ε (scale N)) ε := by
  refine (((pad_series.logPow 2).factor 4 |>.logPow ⌈ε⌉₊).left
    (Series.ceiling c p)).mono ?_
  intro N _
  let a := 4 * (pad N)^2
  have t : 0 < a := Nat.mul_pos (by decide) (Nat.pow_pos (pad_pos _))
  have g : (a:ℝ)^ε ≤ (↑(a^⌈ε⌉₊):ℝ) := by
    rw [Nat.cast_pow,← Real.rpow_natCast] <;> try positivity
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ a from t)) (Nat.le_ceil _)
  change ⌈C*((↑(a*N):ℝ)^ε)⌉₊ ≤ a^⌈ε⌉₊ * ⌈C*(N:ℝ)^ε⌉₊
  rw [Nat.ceil_le,Nat.cast_mul a N,Nat.cast_mul (a^⌈ε⌉₊),Real.mul_rpow (by positivity) (by positivity),
    ← mul_assoc,mul_comm C,mul_assoc]
  exact mul_le_mul g (Nat.le_ceil (C*(N:ℝ)^ε)) (by positivity) (by positivity)

def fuel (q : Arithmetic ε) (N : ℕ) :=
  1+TimeSplit.factor q.thin ε (scale N)

def exchangeRate (q : Arithmetic ε) (N : ℕ) :=
  TimeSplit.factor (MM.Schur.factor q.schur q.menu ε) ε (scale N)

theorem fuel_series (q : Arithmetic ε) : Series (fuel q) ε :=
  (padded_series q.valid.thin.pos.le q.valid.positive.le).initial 1

theorem exchange_series (q : Arithmetic ε) : Series (exchangeRate q) ε := by
  have s := q.valid.schur.pos
  have t := q.valid.menu.pos
  apply padded_series _ q.valid.positive.le
  unfold MM.Schur.factor
  positivity

theorem inflated (p : M^2 ≤ 4*N) : (pad N*M)^2 ≤ scale N := by
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ p).trans_eq (by unfold scale;ring)

theorem supply (q : Arithmetic ε) (p : M^2 ≤ 4*N) (K : Type) [Field K] :
    Parcel.Supply q.kernels.thin K ((pad N*M)^2) (fuel q N) := by
  apply Parcel.supply q.valid (Nat.add_pos_left (by decide) _)
  refine le_trans ?_ ((Nat.le_ceil (q.thin*(scale N:ℝ)^ε)).trans ?_)
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (inflated p)) q.valid.positive.le)
      q.valid.thin.pos.le
  exact Nat.cast_le.mpr (Nat.le_add_left ..)

end SizePlan

end
end FastLDMI.Global.Cache
