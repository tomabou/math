import NR53.LapwingPriceRates

/-! The opening allowance also covers the scalar pass cap and the explicitly scanned fee array. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer.MiddleRun
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval Period Period.Bound
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
  {b d : Board F}
  {X : Snapshot x.1.rows x.1.pairs x.2.1}
  {T₀ : I → ℝ} {Q₀ : I → ℕ}
open Renew Period.Stock.Meter
variable {i : Call F}

variable {H : ℕ}
  {s t : Frame i} {j : ℕ}
open Wedge.Spin.Deferred.Ledger Hidden
variable {E : ℕ}

theorem small_terms (h : 0 < δ) (p : 0 < u) :
    (↑(1000000002*(u^12*N) : ℕ):ℝ) ≤ opening δ u N := by
  have a : (1:ℝ) ≤ ((u^12:ℕ):ℝ)^δ :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (pow_pos p _)) h.le
  have b : (u:ℝ)^12 ≤ (u:ℝ)^15 :=
    pow_le_pow_right₀ (Nat.one_le_cast.mpr p) (by decide)
  have w : (1:ℝ) ≤ (logFactor (200*N):ℝ)^2 :=
    one_le_pow₀ (Nat.one_le_cast.mpr (logFactor_pos _))
  apply le_trans _ (Shipment.small_fare u N δ)
  unfold openPrice entryFee
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at a ⊢
  rw [mul_comm ((u:ℝ)^12)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (mul_le_mul (le_mul_of_one_le_right (Nat.cast_nonneg _) a)
    b (by positivity : 0 ≤ (u:ℝ)^12) (by positivity : 0 ≤ (N:ℝ)*((u:ℝ)^12)^δ)).trans
      (le_mul_of_one_le_right (by positivity : 0 ≤ (N:ℝ)*((u:ℝ)^12)^δ*u^15) w)

theorem allocations (h : 0 < δ) (i : Call F) :
    1 ≤ opening δ i.u i.N ∧
    (↑(limit i.u+i.N : ℕ):ℝ) ≤ opening δ i.u i.N ∧
    (↑(9*(i.u^12*i.N) : ℕ):ℝ) ≤ opening δ i.u i.N ∧
    (i.N:ℝ) ≤ opening δ i.u i.N ∧
    (i.x.1.pairs:ℝ) ≤ opening δ i.u i.N := by
  have a := i.mid.scope.positive
  have b := i.mid.scope.count
  have n : 0 < i.N := by omega
  have y := Nat.le_mul_of_pos_left i.N (pow_pos a 12)
  have l := (Nat.pow_le_pow_right a (by decide : 6 ≤ 12)).trans
    (Nat.le_mul_of_pos_right _ n)
  have q : limit i.u = 361164*i.u^6 := by unfold limit; ring
  have t := small_terms (N:=i.N) h a
  refine ⟨(Nat.one_le_cast.mpr (by omega)).trans t, (Nat.cast_le.mpr ?_).trans t,
    (Nat.cast_le.mpr ?_).trans t,(Nat.cast_le.mpr ?_).trans t,(Nat.cast_le.mpr ?_).trans t⟩ <;>
    omega

theorem clean_price (δ : ℝ) (a : Settings) (N : ℕ) :
    Broad.fee δ a.2.1.1 N ≤ opening δ a.2.1.1 N :=
  Shipment.cheap δ a N

theorem restoration_price (δ : ℝ) (u N : ℕ) :
    entryFee δ u N 15 ≤ opening δ u N :=
  (le_mul_of_one_le_left (by unfold entryFee; positivity)
    (show (1:ℝ) ≤ 1000000002 by norm_num)).trans (Shipment.small_fare ..)

end NR53.Branched.Rescan.Outer.MiddleRun
