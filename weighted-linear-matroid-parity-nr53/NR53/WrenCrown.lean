import NR53.QuailLeaf
import NR53.TierUnits
import NR53.HoopoeSupported

/-! Compare logarithmic scan costs with the multiplier used by the interval program. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Upper
open Finset Substitute Substitute.Pool Branch NR53.Recovery.Labels
variable {m D m' D' n N : ℕ} {s B : ℝ}
open Pins
variable {F : Type} [Field F] [DecidableEq F] {J K : Type*}
variable {h u r w ℓ k : ℕ} {δ : ℝ}
open Ordinary.Route
variable {c H₀ L i j : ℕ} {x y : ℝ}

def margin (δ : ℝ) (u N : ℕ) := ((↑(u^12):ℝ)^δ)*(logFactor N:ℝ)^2

theorem margin_nn (δ : ℝ) (u N : ℕ) : 0 ≤ margin δ u N := by
  unfold margin
  positivity

theorem margin_rate (δ : ℝ) (u N : ℕ) :
    (N:ℝ)*margin δ u N = Interval.rate δ u N := by
  unfold margin Interval.rate multiplier
  ring

theorem margin_log (p : 0 < u) (e : 0 < δ) (N : ℕ) :
    (logFactor N:ℝ) ≤ margin δ u N := by
  have z : 1 ≤ (↑(u^12):ℝ)^δ :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (pow_pos p _)) e.le
  exact (le_self_pow₀ (Nat.one_le_cast.mpr (logFactor_pos _)) (by decide : 2 ≠ 0)).trans
    (le_mul_of_one_le_left (by positivity) z)

/-! Power bounds use the same scale as the original ordinary call. No exponent loss depends on the output. -/
theorem padded_power (p : 0 < u) (e : 0 < δ) {a : ℝ} (q : 0 ≤ a)
    (d : i ≤ 12) (r : (i:ℝ)*a = j) (b : n ≤ c*u^i) :
    (n:ℝ)^(a+δ) ≤ (c:ℝ)^(a+δ)*(u:ℝ)^j*(↑(u^12):ℝ)^δ := by
  have x : (↑(u^i):ℝ)^a = (u:ℝ)^j := by
    rw [Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg _),r,Real.rpow_natCast]
  have z : (↑(u^i):ℝ)^δ ≤ (↑(u^12):ℝ)^δ :=
    Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (Nat.pow_le_pow_right p d)) e.le
  apply (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr b) (by linarith : 0 ≤ a+δ)).trans
  rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_add (by positivity : 0 < (↑(u^i):ℝ)),x,← mul_assoc]
  exact mul_le_mul_of_nonneg_left z (by positivity)

theorem from_eight (p : 0 < u) (e : 0 < δ) (a : h ≤ c*u^8) (N : ℕ) :
    limitRate δ h N ≤ (c:ℝ)^(1/4+δ)*(u:ℝ)^2*margin δ u N := by
  unfold limitRate margin
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (padded_power p e (by norm_num) (by decide) (by norm_num) a) (by positivity)

/-! Adjust the leaf price and the logarithm for a fixed dilation of the ambient width. -/
theorem padded_log (n : ℕ) (a : w ≤ n*N) (L : ℕ) :
    (logFactor (L*w):ℝ) ≤ ((L*n:ℕ)+1:ℝ)*logFactor N := by
  have b : L*w ≤ L*n*N := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ a
  exact_mod_cast logFactor_scale (m:=L*w) (n:=N) (k:=L*n) b

def scanRate (δ : ℝ) (c : ℕ) :=
  (unitFee (9/4+δ)+8)*((640*c:ℕ)+1:ℝ)*c

def leafRate (δ : ℝ) (c : ℕ) :=
  (c:ℝ)*(c:ℝ)^(1/4+δ)*(c+1:ℝ)^2

theorem ends (p : 0 < u) (e : 0 < δ) (a : h ≤ c*u^8) (b : w ≤ c*N)
    (r : B ≤ (c:ℝ)*limitRate δ h w) :
    B ≤ leafRate δ c*(u:ℝ)^2*margin δ u N := by
  have l : (logFactor w:ℝ) ≤ (c+1:ℝ)*logFactor N :=
    by simpa using padded_log c b 1
  have k : limitRate δ h w ≤ (c+1:ℝ)^2*limitRate δ h N := by
    unfold limitRate
    rw [mul_left_comm ((c+1:ℝ)^2),← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) l 2) (by positivity)
  refine r.trans ((mul_le_mul_of_nonneg_left
    (k.trans (mul_le_mul_of_nonneg_left (from_eight p e a N) (by positivity)))
      (by positivity)).trans_eq ?_)
  unfold leafRate
  ring

/-! The remaining height costs at most a constant times the square of the scale at one row. -/
theorem levels (p : 0 < u) (e : 0 < δ) (a : D ≤ c*u^2) (b : w ≤ c*N) :
    (unitFee (9/4+δ)+8)*logFactor (640*w)*D ≤
      scanRate δ c*(u:ℝ)^2*margin δ u N := by
  have h := unitFee_nn (show (2:ℝ) < 9/4+δ by linarith)
  have v := margin_nn δ u N
  have t : (logFactor (640*w):ℝ) ≤ ((640*c:ℕ)+1:ℝ)*margin δ u N :=
    (padded_log c b 640).trans (mul_le_mul_of_nonneg_left (margin_log p e N) (by positivity))
  have r : (D:ℝ) ≤ c*(u:ℝ)^2 := by exact_mod_cast a
  exact (mul_le_mul (mul_le_mul_of_nonneg_left t (by positivity)) r (by positivity)
    (by positivity)).trans_eq (by unfold scanRate; ring)

def stagesFee (δ : ℝ) (c : ℕ) :=
  (c:ℝ)*c*(scanRate δ c+leafRate δ c)

theorem rates_nn (e : 0 < δ) (c : ℕ) : 0 ≤ scanRate δ c ∧ 0 ≤ leafRate δ c := by
  have a := unitFee_nn (show (2:ℝ) < 9/4+δ by linarith)
  unfold leafRate scanRate
  constructor <;> positivity

/-! Sum the fixed cost of all upper levels and the disjoint row contributions from all terminal pages. -/
structure Bounds (δ : ℝ) (u N c m w D : ℕ) (B : ℝ) : Prop where
  rows : m ≤ c*u^12
  width : w ≤ c*N
  depth : D ≤ c*u^2
  leaves : ∃ h, h ≤ c*u^8 ∧ B ≤ (c:ℝ)*limitRate δ h w

theorem Bounds.fixed (p : 0 < u) (e : 0 < δ) (f : Bounds δ u N c m w D B) :
    (m:ℝ)*rate (9/4+δ) w B D ≤ stagesFee δ c*(u:ℝ)^14*Interval.rate δ u N := by
  obtain ⟨h,t,r⟩ := f.leaves
  have x := add_le_add (levels p e f.depth f.width) (ends p e t f.width r)
  have y : (m:ℝ)*w ≤ ((c:ℝ)*u^12)*(c*N) := by
    exact_mod_cast Nat.mul_le_mul f.rows f.width
  have v := margin_nn δ u N
  obtain ⟨s₀,s₁⟩ := rates_nn e c
  unfold rate
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_left x (by positivity)).trans
  refine (mul_le_mul_of_nonneg_right y (by positivity)).trans_eq ?_
  rw [← margin_rate]
  unfold stagesFee
  ring

/-! Price of one root or one actual returned mask on the ordinary or exceptional scale. -/
def priceCoeff (δ : ℝ) (c : ℕ) :=
  unitFee (9/4+δ)*c*(c:ℝ)^(5/4+δ)

theorem stake_bound (p : 0 < u) (e : 0 < δ) (b : w ≤ c*N) (d : i ≤ 12)
    (q : (i:ℝ)*(5/4) = j) (a : k ≤ c*u^i) :
    stake (9/4+δ) w k ≤ priceCoeff δ c*(u:ℝ)^j*Interval.rate δ u N := by
  have g := unitFee_nn (show (2:ℝ) < 9/4+δ by linarith)
  have l : (↑(u^12):ℝ)^δ ≤ margin δ u N :=
    le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (Nat.one_le_cast.mpr (logFactor_pos _)))
  have v := padded_power p e (by norm_num) d q ((Nat.sub_le k 1).trans a)
  have r : (w:ℝ) ≤ c*(N:ℝ) := by exact_mod_cast b
  rw [stake,excess,show (9:ℝ)/4+δ-1 = 5/4+δ by ring]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left r g)
    (v.trans (mul_le_mul_of_nonneg_left l (by positivity))) (by positivity) (by positivity)).trans_eq ?_
  rw [← margin_rate]
  unfold priceCoeff
  ring

/-! Allow a common scale to pay the fixed cost and both mask charges with a dimension-independent coefficient. -/
def coefficient (δ : ℝ) (c : ℕ) := stagesFee δ c + priceCoeff δ c + priceCoeff δ c

theorem coefficient_nn (e : 0 < δ) (c : ℕ) : 0 ≤ coefficient δ c := by
  have g := unitFee_nn (show (2:ℝ) < 9/4+δ by linarith)
  obtain ⟨s,t⟩ := rates_nn e c
  unfold coefficient stagesFee priceCoeff
  positivity

theorem raise_scales (p : 0 < u) (e : 0 < δ) (N : ℕ)
    (a : x ≤ y*(u:ℝ)^i*Interval.rate δ u N) (b : 0 ≤ y) (d : i ≤ j) :
    x ≤ y*(u:ℝ)^j*Interval.rate δ u N := by
  have q := (Nat.cast_nonneg (α:=ℝ) N).trans
    (multiplier_ge (pow_pos p 12) e.le N)
  exact a.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (Nat.one_le_cast.mpr p) d) b) q)

theorem mask_price (p : 0 < u) (e : 0 < δ) (b : w ≤ c*N)
    (a : k ≤ c*u^i) (g : i ≤ 12) (q : (i:ℝ)*(5/4) = j) {o : ℕ} (l : j ≤ o) :
    stake (9/4+δ) w k ≤ priceCoeff δ c*(u:ℝ)^o*Interval.rate δ u N := by
  have r := unitFee_nn (show (2:ℝ) < 9/4+δ by linarith)
  exact raise_scales p e N (stake_bound p e b g q a) (by unfold priceCoeff; positivity) l

/-! Charge the final read of the selected mask even when every shelf returns the empty choice. -/
section
variable {d a b o : ℕ}

def crownCoeff (δ : ℝ) (c : ℕ) := ((c:ℝ)+1)+coefficient δ c

theorem crownCoeff_nn (e : 0 < δ) (c : ℕ) : 0 ≤ crownCoeff δ c :=
  add_nonneg (by positivity) (coefficient_nn e _)

theorem mask_scan (p : 0 < u) (e : 0 < δ) (n : 0 < N) (z : w ≤ c*N) (o : ℕ) :
    (w:ℝ)+1 ≤ ((c:ℝ)+1)*(u:ℝ)^o*Interval.rate δ u N := by
  have l : (N:ℝ) ≤ Interval.rate δ u N := multiplier_ge (pow_pos p 12) e.le N
  have r : (w:ℝ) ≤ c*(N:ℝ) := by exact_mod_cast z
  refine raise_scales (i:=0) p e N ?_ (by positivity) (Nat.zero_le _)
  rw [pow_zero,mul_one,add_mul,one_mul]
  exact add_le_add (r.trans (mul_le_mul_of_nonneg_left l (by positivity))) 
    ((Nat.one_le_cast.mpr n).trans l)

/-! Read the prepayment from the ordinary search and the second charge from the selected labels of the resulting call. -/
theorem crown_bound (p : 0 < u) (e : 0 < δ) (n : 0 < N)
    (f : Bounds δ u N c m w (d+1) B)
    (v : a ≤ c*u^i) (z : b ≤ c*u^i)
    (g : i ≤ 12) (q : (i:ℝ)*(5/4) = j) (l : j ≤ o) (r : 14 ≤ o) :
    Book.crownTime δ B m w d a b ≤ crownCoeff δ c*(u:ℝ)^o*Interval.rate δ u N := by
  obtain ⟨s,t⟩ := rates_nn e c
  have h := raise_scales p e N (f.fixed p e) (by unfold stagesFee; positivity) r
  have x := mask_price p e f.width v g q l
  have y := mask_price p e f.width z g q l
  refine (add_le_add (mask_scan p e n f.width o) (add_le_add (add_le_add h x) y)).trans_eq ?_
  unfold crownCoeff coefficient
  ring

end

end NR53.Recovery.Upper
