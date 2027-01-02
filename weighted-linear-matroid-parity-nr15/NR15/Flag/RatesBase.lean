import NR15.Tier.AgStorm
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil.Pinnacle.Express

open Matrix Finset Front Branched Forest Observed
open NR15 NR15.Root NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ} {n d p N H R h t T b k Q₁ Q₂ W : ℕ}

def tax (δ : ℝ) (N H R b k Q₁ Q₂ : ℕ) :=
  100000000000 * ((logFactor (36*N):ℝ) + 1)^3 * (6*(H:ℝ)+1)^(2*δ) *
    ((N:ℝ)*H*H*R*R + (N:ℝ)*b*k + (N:ℝ)*H*((Q₁:ℝ)+Q₂))

structure Rates (δ : ℝ) (n d N H R T b k Q₁ Q₂ W : ℕ) : Prop where
  visit : Visit δ n d N H b W k Q₁ Q₂ (6*T) (tax δ N H R b k Q₁ Q₂) (logFactor (36*N))
  load : (Bar.charge (36*N) (6*H) 0:ℝ) ≤ tax δ N H R b k Q₁ Q₂
  down : lowerCost n d T ≤ tax δ N H R b k Q₁ Q₂
  up : ∀ {F : Type} (u : Atlas F), (Repair.printed u.1).1 = (n,d) →
    u.1.1.2.1 = 6*T → Veil.cost T u ≤ tax δ N H R b k Q₁ Q₂
  afterGate : Refit.expense δ N H R ≤ tax δ N H R b k Q₁ Q₂
  setup : 2*Refit.setup N H ≤ tax δ N H R b k Q₁ Q₂
  width : (n:ℝ) ≤ tax δ N H R b k Q₁ Q₂
  delay : logFactor N ≤ logFactor (36*N)

namespace Ledger

def size (N H R b k Q₁ Q₂ : ℕ) :=
  (N:ℝ)*H^2*R^2 + (N:ℝ)*b*k + (N:ℝ)*H*((Q₁:ℝ)+Q₂)

def L (N : ℕ) := (logFactor (36*N):ℝ)+1
def gain (δ : ℝ) (H : ℕ) := (6*(H:ℝ)+1)^(2*δ)
def full (δ : ℝ) (N H R b k Q₁ Q₂ : ℕ) :=
  L N^3 * gain δ H * size N H R b k Q₁ Q₂
def core (N H R b k Q₁ Q₂ : ℕ) := L N^2 * size N H R b k Q₁ Q₂

theorem rich (N : ℕ) : 1 ≤ L N := by unfold L; simp
theorem rich2 (N : ℕ) : 1 ≤ L N^2 := one_le_pow₀ (rich _)

theorem logarithm {m : ℕ} (h : m ≤ 36*N) : (logFactor m:ℝ)+1 ≤ L N :=
  add_le_add_left (Nat.cast_le.mpr (logFactor_mono h)) _

theorem gain_one (dt : 0 < δ) (H : ℕ) : 1 ≤ gain δ H := by
  apply Real.one_le_rpow
  · simp
  · positivity

theorem gain_lower (dt : 0 < δ) (H : ℕ) {x : ℕ} (h : x ≤ 6*H) :
    ((x*x:ℕ):ℝ)^δ ≤ gain δ H := by
  unfold gain
  rw [Real.rpow_mul (by positivity),Real.rpow_two,Nat.cast_mul,sq]
  have a : (x:ℝ) ≤ 6*H+1 := le_trans (by exact_mod_cast h : _ ≤ 6*(H:ℝ)) (by simp)
  exact Real.rpow_le_rpow (by positivity) (mul_self_le_mul_self (by positivity) a) dt.le

theorem full_cost (dt : 0 < δ) {X : ℝ} (g : X ≤ 100000000000*full δ N H R b k Q₁ Q₂) :
    X ≤ tax δ N H R b k Q₁ Q₂ := by
  unfold tax
  unfold full size gain L at g
  convert g using 1
  ring

theorem full_core (dt : 0 < δ) :
    core N H R b k Q₁ Q₂ ≤ full δ N H R b k Q₁ Q₂ := by
  unfold core full
  apply mul_le_mul_of_nonneg_right _ (by unfold size; positivity)
  exact (pow_le_pow_right₀ (rich _) (by decide : 2 ≤ 3)).trans
    (le_mul_of_one_le_right (by unfold L; positivity) (gain_one dt _))

theorem fund (dt : 0 < δ) {X : ℝ} (g : X ≤ 100000000000*core N H R b k Q₁ Q₂) :
    X ≤ tax δ N H R b k Q₁ Q₂ :=
  full_cost dt (g.trans (mul_le_mul_of_nonneg_left (full_core dt) (by norm_num)))

structure Plan (n d N H R T b W : ℕ) : Prop where
  width : (n:ℝ)+1 ≤ N
  rank : (d:ℝ)+1 ≤ (H:ℝ)^2
  height : 1 ≤ (H:ℝ)
  room : (H:ℝ)^2 ≤ N
  radius : 1 ≤ (R:ℝ)
  small : R ≤ H
  time : (T:ℝ) ≤ (R:ℝ)^2
  limit : (b:ℝ) ≤ H
  bound : ((W:ℝ)+1)*b^2 ≤ 3*(N:ℝ)*b
  cells : (d:ℝ)*W ≤ 2*(N:ℝ)*b

theorem plan (a : Rail.Scale n d p N H R h t T)
    (bh : b ≤ H) (w : W*H*H ≤ 2*N*b) :
    Plan n d N H R T b W := by
  have q := a.room
  have j := a.wide
  have y := a.rank
  have m := a.large
  have i := a.small
  have h : H ≤ H*H := Nat.le_mul_of_pos_right _ (by omega)
  have t : W*b*b ≤ 2*N*b := le_trans (by gcongr) w
  have z : W*d ≤ 2*N*b := le_trans
    (Nat.mul_le_mul_left W (show d ≤ H*H by omega)) (by rw [←mul_assoc]; exact w)
  constructor
  · exact_mod_cast (by omega : n+1 ≤ N)
  · exact_mod_cast (by rw [sq]; omega : d+1 ≤ H^2)
  · exact_mod_cast (by omega : 1 ≤ H)
  · exact_mod_cast (by rw [sq]; omega : H^2 ≤ N)
  · exact_mod_cast a.positive
  · omega
  · exact_mod_cast (show T ≤ R^2 by rw [sq];exact a.time)
  · exact_mod_cast bh
  · have x : b*b ≤ N*b := Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast (show (W+1)*b^2 ≤ 3*N*b by rw [sq,add_mul,one_mul,← mul_assoc]; nlinarith)
  · rw [mul_comm]
    exact_mod_cast z

end Ledger
end NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
