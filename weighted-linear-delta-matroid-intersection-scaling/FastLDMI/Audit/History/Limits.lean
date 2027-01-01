import FastLDMI.Audit.History.Observed

/-! # Explicit bounds in the previous exposed debt

The digit's input canopy and internal lengths have been eliminated.
For fixed dimension and weight magnitude every bound below is affine
in the one incoming scalar R. The definitions are proof quantities.
-/

open Finset LDMI Sum
namespace FastLDMI.Audit.History
open Scaling Numeric Numeric.Dispatch Numeric.Entry Numeric.Entry.StorageOps Numeric.Entry.Code
  Global Tier.Install Tier.Service Tier.Tail

set_option synthInstance.maxSize 1500

variable {m i : ℕ} {K : Type} [Field K] [DecidableEq K]
    {p : Global.Bank m i K} {v : Vouchers} {k : Global.Prices}
    {b c : Fin i → ℤ} {P : Entry.Canopy (Fin m) (Fin i) K}
    {y : Dual.Result m i (Global.Slot m i K)}
    {h : 0 < m} {W t : ℕ}

def branches (n W R : ℕ) := budget n (feeCap n W) R

def roofBound (n W R : ℕ) := 2 * feeCap n W + R + branches n W R

def restored (n W R : ℕ) := roofBound n W R + (1 + branches n W R)

def priceBound (n W R : ℕ) :=
  2 * (n * feeCap n W) + 2 * restored n W R + (1 + branches n W R)

def shiftBound (n W R : ℕ) := priceBound n W R + restored n W R

structure Estimate (n W R : ℕ) (l : Dual.Limits) : Prop where
  fee : l.unit ≤ (feeCap n W : ℤ)
  length : l.length ≤ 1 + branches n W R
  start : l.dual ≤ restored n W R
  price : l.top ≤ (priceBound n W R : ℤ)
  shift : l.step ≤ (shiftBound n W R : ℤ)

theorem Observed.input {R : ℕ} (s : Observed p W y P) (dim : i ≤ p.n)
    (r : debt (store y) ≤ R) :
    P.tree.lengthSum ≤ 1 + branches p.n W R ∧
    Dual.rangeBound P.q ≤ roofBound p.n W R := by
  have k : budget (Fintype.card (Fin i)) (feeCap p.n W) (debt (store y)) ≤
      branches p.n W R := by
    unfold branches budget
    rw [Fintype.card_fin]
    gcongr
  refine ⟨s.length.trans (Nat.add_le_add_left k _),?_⟩
  apply Finset.sup_le
  intro j _
  have a := s.prices j
  unfold roofBound
  change (P.q j).natAbs ≤ _
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs]
  omega

theorem Observed.estimate {R : ℕ} (s : Observed p W y P) (dim : i ≤ p.n)
    (r : debt (store y) ≤ R)
    (width : Dual.rangeBound c ≤ Scaling.Driver.Shield.width p.n W) :
    Estimate p.n W R (Dual.carryLimits p.n c P) := by
  obtain ⟨len,price⟩ := s.input dim r
  obtain ⟨u,top,step⟩ := Dual.carry_range width P
  have k : Dual.chargeLimit p.n W ≤ (feeCap p.n W : ℤ) := by unfold feeCap; omega
  have e : (p.n : ℤ) * Dual.chargeLimit p.n W ≤ ((p.n * feeCap p.n W : ℕ) : ℤ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left k (by omega)
  refine ⟨u.trans k,len,?_,?_,?_⟩
  · change P.tree.lengthSum + Dual.rangeBound P.q ≤ _
    unfold restored
    omega
  · unfold Dual.restoredLimit at top
    unfold priceBound restored
    omega
  unfold Dual.restoredLimit at step
  unfold shiftBound priceBound restored
  omega

end FastLDMI.Audit.History
