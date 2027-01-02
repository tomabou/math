import NR15.Flag.RatesShape
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.StaticCost
open NR53 NR53.Repair.Actual.Middle.Veil
open Pinnacle.Express
open Pinnacle.Express.Ledger (L gain rich rich2 logarithm gain_one gain_lower)
open NR15 NR15.Root
variable {δ : ℝ} {n d p N H M a b t T k Q : ℕ}


variable {B G K : ℕ}

/-- The packet of width `K` needs `B*K` sites. Round up in units of `H`. -/
def quot (H B K : ℕ) := B*K/H + 1

theorem quota (h : 1 ≤ H) : B*K ≤ H*quot H B K := by
  unfold quot
  rw [Nat.mul_add,Nat.mul_one]
  have y := Nat.mod_lt (B*K) h
  have z := Nat.mod_add_div (B*K) H
  omega

theorem ceiling : H*quot H B K ≤ B*K+H := by
  unfold quot
  rw [Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add_right (Nat.mul_div_le (B*K) H) _

theorem quot_mono (h : B ≤ G) (k : K ≤ Q) : quot H B K ≤ quot H G Q := by
  unfold quot
  exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul h k)) _

theorem adjusted (h : 1 ≤ H) (c : 4*a+14 ≤ B) :
    (4*a+14)*K ≤ H*quot H B K :=
  (Nat.mul_le_mul_right K c).trans (quota h)

/-- The inner width can also be paid by the same rounded packet. -/
theorem panel (h : 1 ≤ H) (g : H ≤ B*M) : K/M ≤ quot H B K := by
  apply Nat.le_of_mul_le_mul_left _ h
  calc
    _ ≤ (B*M)*(K/M) := Nat.mul_le_mul_right _ g
    _ = B*(M*(K/M)) := by rw [Nat.mul_assoc]
    _ ≤ B*K := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    _ ≤ _ := quota h

def linear (δ : ℝ) (N H M B K : ℕ) :=
  100000000000 * ((logFactor (36*N):ℝ)+1)^3 * (6*(H:ℝ)+1)^(2*δ) *
    ((N:ℝ)*H*H*M + (N:ℝ)*B*K)

namespace Shape
variable (s : Shape N H M)
include s

theorem quotients :
    cap δ N H M (quot H B k) (quot H B K) ≤ 3 * linear δ N H M B (k+K) := by
  have g : H*(quot H B k + quot H B K) ≤ B*(k+K)+2*(H*H*M) := by
    rw [Nat.mul_add,Nat.mul_add]
    have e : H ≤ H*H*M :=
      (Nat.le_mul_of_pos_right H s.large).trans (Nat.le_mul_of_pos_right _ s.radius)
    have u := ceiling (B:=B) (H:=H) (K:=k)
    have w := ceiling (B:=B) (H:=H) (K:=K)
    omega
  have y : (H:ℝ)*((quot H B k:ℝ)+(quot H B K:ℝ)) ≤
      (B:ℝ)*((k:ℝ)+K)+2*((H:ℝ)*H*M) := by exact_mod_cast g
  unfold cap linear
  rw [mul_left_comm 3]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Nat.cast_add]
  linarith only [mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) N),
    (show 0 ≤ (N:ℝ)*B*((k:ℝ)+K) by positivity)]

end Shape
end NR15.Flag.StaticCost
