import FastLDMI.Global.Logger.Main
import FastLDMI.Global.Finder.RequestFamily

/-! # The geometric decrease in the weighted calls -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Spiral
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N M D B n x y r u t A j b : ℕ}
    {p : Bank (rows i) i K} {v : Vouchers} {k : Prices}
    {ε a c : ℝ} {q : Arithmetic ε} {f : ScaleFees}
    {data : Label m i}


abbrev rt := Dispatch.root

theorem quad (n : ℕ) : n ≤ rt n ^ 2 := (Nat.lt_succ_sqrt' n).le

theorem degree (p : 0 < N) :
    (rt N * rt (rt N))^4 ≤ 1024*N^3 := by
  calc
    _ = rt N ^4 * (rt (rt N)^2)^2 := by ring
    _ ≤ rt N ^4 * (4*rt N)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (root_sq (root_pos _)) _)
    _ = 16*(rt N ^2)^3 := by ring
    _ ≤ 16*(4*N)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (root_sq p) _)
    _ = _ := by ring

def floor := 13000^4*1024

theorem decreases (p : floor < N) (h : i ≤ 12*Finder.Plate.cutoff N) : size i < N := by
  have n : 0 < N := Nat.zero_lt_of_lt p
  have x : 0 < rt N*rt (rt N) := Nat.mul_pos (root_pos _) (root_pos _)
  have t : size i ≤ 13000*(rt N*rt (rt N)) := by
    rw [Finder.Plate.cutoff,Nat.mul_assoc] at h
    unfold size
    unfold rt at *
    omega
  apply (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 4 ≠ 0)).mp
  calc
    _ ≤ (13000*(rt N*rt (rt N)))^4 := Nat.pow_le_pow_left t _
    _ ≤ 13000^4*(1024*N^3) := by rw [mul_pow];exact Nat.mul_le_mul_left _ (degree n)
    _ = floor*N^3 := by rw [floor,Nat.mul_assoc]
    _ < N*N^3 := Nat.mul_lt_mul_of_pos_right p (Nat.pow_pos n)
    _ = _ := by ring

theorem slack_cover (N : ℕ) : N ≤ Finder.Plate.slack N ^16 := by
  have t := (quad N).trans (Nat.pow_le_pow_left (quad (rt N)) 2)
  have u := (quad (rt (rt N))).trans (Nat.pow_le_pow_left (quad _) 2)
  rw [← pow_mul] at t u
  exact t.trans ((Nat.pow_le_pow_left u _).trans_eq (by rw [← pow_mul];rfl))

theorem dimensions (y : M^2 ≤ 4*size i) :
    (size i)^2*M ≤ (256^2*32)*((i+1)^2*rt (i+1)) := by
  have n : size i ≤ 256*(i+1) := by unfold size;omega
  have m : M ≤ 32*rt (i+1) := by
    apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    exact y.trans ((Nat.mul_le_mul_left _ n).trans (by have := quad (i+1);omega))
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left n 2) m).trans_eq (by ring)

def pitch (N : ℕ) := 18+4*bits N

theorem bits_mono (l : n ≤ N) : bits n ≤ bits N := by
  by_cases t : 0 < n
  · exact le_of_not_gt (fun a => (bits_cover N).not_ge (((bits_test t _).mpr a).trans l))
  rw [show n=0 by omega]
  exact bits_pos _

theorem horizon_le (y : 0 < n) (x : n ≤ N) : horizon n N+1 ≤ pitch N := by
  have t : bits (N+1) ≤ bits N+1 := by
    apply le_of_not_gt
    intro a
    have b := (bits_test (Nat.succ_pos N) _).mpr a
    rw [pow_succ] at b
    have := bits_cover N
    omega
  have := horizon_small (W:=N) y
  have := bits_mono x
  unfold pitch
  omega

theorem pitch_profile : Series pitch 0 := (Series.logarithm.factor 4).initial 18

theorem pitch_pos (N : ℕ) : 0 < pitch N := by unfold pitch;omega

end
end FastLDMI.Global.Spiral
