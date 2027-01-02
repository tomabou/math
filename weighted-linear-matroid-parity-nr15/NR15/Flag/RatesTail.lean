import NR15.Flag.RatesCap
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil.Pinnacle.Express

open Matrix Finset Front Branched NR53.Repair.Actual.Forest Observed
open NR15 NR15.Root NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ} {n d p N H R h t T b k Q₁ Q₂ W : ℕ}


namespace Ledger
theorem rates_cost {F : Type} (p : ℕ) (y : Atlas F) : cost p y =
    1 + 6*(p:ℝ)*(p+1) + (2*ticket (p+1) (3*p)+6*(p:ℝ)) * visitTime y.1.1 := by
  have m : (∑ j ∈ range (6*p), (span p j:ℝ)) = 2*ticket (p+1) (3*p) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (show ∑ j ∈ range (6*p), span p j = 2*ticket (p+1) (3*p) from
      by rw [show 6*p = 2*(3*p) by omega,span_sum])
  unfold cost charge upCost
  rw [sum_add_distrib,← sum_mul,sum_add_distrib,sum_add_distrib,m]
  simp [sum_const]
  ring

namespace Plan
variable (a : Plan n d N H R T b W)
include a

theorem center :
    Transmit.charge n d b W (74*k) ≤ 226*size N H R b k Q₁ Q₂ := by
  have i : (n:ℝ)*d ≤ size N H R b k Q₁ Q₂ :=
    (mul_le_mul a.n_le a.d_le (by positivity) (by positivity)).trans a.H_size
  have j : (n:ℝ)*b*k ≤ size N H R b k Q₁ Q₂ :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right a.n_le (by positivity)) (by positivity)).trans mid_le
  have l : (d:ℝ)*W*k ≤ 2*size N H R b k Q₁ Q₂ := by
    refine (mul_le_mul_of_nonneg_right a.cells (Nat.cast_nonneg k)).trans ?_
    rw [mul_assoc 2,mul_assoc 2]
    exact mul_le_mul_of_nonneg_left mid_le (by norm_num)
  have m : (d:ℝ) ≤ size N H R b k Q₁ Q₂ := a.d_le.trans a.H_load
  have u : (n:ℝ) ≤ size N H R b k Q₁ Q₂ := a.n_le.trans a.N_size
  unfold Transmit.charge
  push_cast
  linarith only [i,j,l,m,u,a.one_size (k:=k) (Q₁:=Q₁) (Q₂:=Q₂)]

theorem trials :
    Transmit.trialsCost n (6*T) b ≤ 50*size N H R b k Q₁ Q₂ := by
  have i : (T:ℝ)*n ≤ size N H R b k Q₁ Q₂ := by
    rw [mul_comm]
    exact (mul_le_mul a.n_le a.time (by positivity) (by positivity)).trans a.R_size
  have j : (T:ℝ)*b*n ≤ size N H R b k Q₁ Q₂ := by
    rw [mul_comm _ (n:ℝ),mul_comm (T:ℝ),←mul_assoc]
    exact (mul_le_mul (mul_le_mul a.n_le (a.limit.trans a.H_big)
      (by positivity) (by positivity)) a.time (by positivity) (by positivity)).trans root_le
  have l : (T:ℝ) ≤ size N H R b k Q₁ Q₂ := a.T_le.trans a.H_load
  have u : (n:ℝ) ≤ size N H R b k Q₁ Q₂ := a.n_le.trans a.N_size
  unfold Transmit.trialsCost Transmit.charge
  push_cast
  linarith only [i,j,l,u,a.one_size (k:=k) (Q₁:=Q₁) (Q₂:=Q₂)]

theorem info :
    Review.cost 0 n d 0 ≤ 222*core N H R b k Q₁ Q₂ := by
  have y : (n:ℝ)+1 ≤ size N H R b k Q₁ Q₂ := a.width.trans a.N_size
  have w : (n+1:ℝ)*((logFactor n:ℝ)+1)^2 ≤ core N H R b k Q₁ Q₂ := by
    rw [mul_comm]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity)
      (logarithm (by have := a.tall; omega)) _) y (by positivity) (by positivity)
  have e : (n+1:ℝ)*(d+1:ℝ) ≤ core N H R b k Q₁ Q₂ := a.board.trans core_le
  unfold Review.cost Review.weight
  simp only [Nat.cast_zero, zero_add, one_pow, one_mul, pow_zero, mul_one]
  linarith only [w,e]

theorem labels (pos : 1 ≤ b) :
    labelBill n d W b k ≤ 1440000222*core N H R b k Q₁ Q₂ := by
  have hop : (b:ℝ)+1 ≤ 2*b := by linarith [(Nat.one_le_cast.mpr pos : 1 ≤ (b:ℝ))]
  have z : (W+1:ℝ)*(b+1:ℝ)^2 ≤ 12*(N:ℝ)*b := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hop 2)
      (by positivity : 0 ≤ (W+1:ℝ))).trans ?_
    linarith only [a.bound]
  have h : Observed.rate W b * k ≤ 12 * core N H R b k Q₁ Q₂ := by
    unfold Observed.rate
    calc
      _ ≤ 12*(N:ℝ)*b * L N^2 * k := by
        have r := logarithm (a.span pos)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul z (pow_le_pow_left₀ (by positivity) r 2) (by positivity) (by positivity)
      _ = 12 * (L N^2 * ((N:ℝ)*b*k)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left mid_le (by positivity)) (by norm_num)
  unfold labelBill
  linarith only [h,a.info (k:=k) (Q₁:=Q₁) (Q₂:=Q₂)]
theorem time_cost {F : Type} (u : Atlas F) (p : (Repair.printed u.1).1 = (n,d))
    (h : u.1.1.2.1 = 6*T) : visitTime u.1.1 ≤ 8*((N:ℝ)*H^2) := by
  change ((Repair.printed u.1).1.1+1:ℝ)*((Repair.printed u.1).1.2+1:ℝ)
    + ((Repair.printed u.1).1.1+1:ℝ)*(u.1.1.2.1+1:ℝ) ≤ _
  rw [p,h]
  dsimp only
  push_cast
  have i := mul_le_mul a.width a.rank (by positivity) (by positivity)
  have j := mul_le_mul a.width
    (show 6*(T:ℝ)+1 ≤ 7*(H:ℝ)^2 by linarith [a.T_le,a.height2]) (by positivity) (by positivity)
  linarith only [i,j]

theorem ticket :
    2*(Veil.ticket (T+1) (3*T):ℝ)+6*T ≤ 12*(R:ℝ)^2*L N := by
  have b : T ≤ N := by exact_mod_cast a.T_le.trans a.room
  have z : (Veil.ticket (T+1) (3*T):ℝ) ≤ ((logFactor (3*T):ℝ)+1)*(3*T) := by
    exact_mod_cast ticket_le (T+1) (3*T)
  have u := z.trans <| mul_le_mul (logarithm (N:=N) (by omega))
    (mul_le_mul_of_nonneg_left a.time (by norm_num : (0:ℝ) ≤ 3)) (by positivity)
    (by unfold L; positivity)
  have v := a.time.trans <| le_mul_of_one_le_right (by positivity) (rich N)
  linarith only [u,v]

theorem upper {F : Type} (u : Atlas F) (p : (Repair.printed u.1).1 = (n,d))
    (h : u.1.1.2.1 = 6*T) :
    Veil.cost T u ≤ 109*core N H R b k Q₁ Q₂ := by
  have l : (N:ℝ)*H^2*R^2*L N ≤ core N H R b k Q₁ Q₂ := by
    rw [mul_comm]
    exact mul_le_mul (by nlinarith [rich N]) root_le (by positivity) (by positivity)
  have j := mul_le_mul a.ticket (a.time_cost u p h)
    (by unfold visitTime aspect; positivity) (by unfold L; positivity)
  have q : (R:ℝ)^2 * (H:ℝ)^2 ≤ core N H R b k Q₁ Q₂ := by
    have w := le_mul_of_one_le_left (by positivity : 0 ≤ (H:ℝ)^2) a.N_one
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right w (by positivity)).trans (root_le.trans core_le)
  have m : (T:ℝ)*(T+1) ≤ (R:ℝ)^2 * (2*(H:ℝ)^2) :=
    mul_le_mul a.time (by linarith [a.T_le,a.height2]) (by positivity) (by positivity)
  have x : 1 ≤ core N H R b k Q₁ Q₂ := a.one_size.trans core_le
  rw [rates_cost]
  linarith only [l,j,q,m,x]
end Plan
end Ledger
end NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
