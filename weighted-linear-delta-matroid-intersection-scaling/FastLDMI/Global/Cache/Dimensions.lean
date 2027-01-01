import FastLDMI.Global.Cache.Menu
import FastLDMI.Falcon.Rate
import FastLDMI.Falcon.Main

/-! # Padding and the cost scales of the auxiliary problem -/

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


def fan (N : ℕ) := Falcon.rate (bits N+2)

theorem fan_pos (N : ℕ) : 0 < fan N := by
  unfold fan Falcon.rate Falcon.fee Falcon.budget
  exact Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.succ_pos _))

theorem fan_series : Series fan 0 := by
  apply (((Series.logarithm.constant 2).constant 1).logPow 3 |>.factor
    16000000000000000000).mono
  intro n _
  exact Falcon.cubic _

def pad (N : ℕ) := 10 + largeLimit N + bits N * (2*(fan N+1))
def scale (N : ℕ) := 4*(pad N)^2*N

theorem bit_bound (h : k ≤ N) : bits k ≤ bits N := by
  by_cases t : 0 < k
  · exact le_of_not_gt (fun a => (bits_cover N).not_ge (((bits_test t _).mpr a).trans h))
  rw [show k=0 by omega];exact bits_pos _

theorem pad_limit (N : ℕ) : largeLimit N + 4 ≤ pad N := by unfold pad;omega
theorem pad_bits (N : ℕ) : bits N + 6 ≤ pad N := by
  have := pad_limit N
  have := bits_pos N
  unfold largeLimit at *
  omega
theorem pad_pos (N : ℕ) : 0 < pad N := by have := pad_limit N;omega

theorem pad_fan (N : ℕ) : fan N + 1 ≤ pad N :=
  (Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans
    ((Nat.le_mul_of_pos_left _ (bits_pos N)).trans (Nat.le_add_left ..))

theorem pad_series : Series pad 0 :=
  (Series.logLimit.initial 10).together
    (Series.logarithm.left ((fan_series.constant 1).factor 2))

theorem length_bound (t : w.len ≤ N) (p : 0 < N) : (Depot.axis w (fan N)).len + 2 ≤ pad N * N := by
  rw [Depot.axis_length]
  have h := bit_bound t
  have m : 1 + (w.len.log2+1)*(2*fan N) + 2 ≤ pad N := by
    change 1 + bits w.len * (2*fan N) + 2 ≤ _
    have := Nat.mul_le_mul h (Nat.mul_le_mul_left 2 (show fan N ≤ fan N+1 by omega))
    unfold pad
    omega
  rw [mul_comm (pad N)]
  have y := Nat.mul_le_mul_left N m
  rw [Nat.mul_add] at y
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ t) (by omega : 2 ≤ N*2)).trans y

theorem enough (t : w.len ≤ N) : w.len ≤ (Depot.axis w (fan N)).len := by
  rw [Depot.axis_length];exact Nat.le_mul_of_pos_right _ (by omega)

end SizePlan

end
end FastLDMI.Global.Cache
