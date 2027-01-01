import FastLDMI.Global.Spiral.Meter

/-! # Closing the recurrence without a circular choice of constants -/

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


def fee (D : ℕ) := 2*block D*(256^2*32)

def returnRate (A N : ℕ) := (A-1)*Finder.Plate.slack N

theorem discount (p : 2 ≤ A) (N : ℕ) :
    1+returnRate A N / Finder.Plate.slack N ≤ A := by
  rw [returnRate,Nat.mul_div_cancel _ (show 0 < Finder.Plate.slack N from root_pos _)]
  omega

theorem return_ok (p : 2 ≤ A) (y : M^2 ≤ 4*size i)
    (z : size i ≤ N)
    (s : fee D*(pitch N*u)^2*(bits N)^3 ≤ Finder.Plate.slack N) :
    A*block D*pitch N*bundle u (size i) M ≤ returnRate A N*(i+1)^2*rt (i+1) := by
  have x : pitch N*u^2*(bits (size i))^2 ≤ (pitch N*u)^2*(bits N)^3 := by
    rw [mul_pow]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _))
      ((Nat.pow_le_pow_left (bits_mono z) _).trans
        (Nat.pow_le_pow_right (bits_pos N) (by decide)))
  have a : A ≤ (A-1)*2 := by omega
  have t := dimensions y
  calc
    _ = A*block D*(pitch N*u^2*(bits (size i))^2)*((size i)^2*M) := by unfold bundle;ring
    _ ≤ (A-1)*2*block D*((pitch N*u)^2*(bits N)^3)*((256^2*32)*((i+1)^2*rt (i+1))) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ a) x) t
    _ = (A-1)*(fee D*(pitch N*u)^2*(bits N)^3)*(i+1)^2*rt (i+1) := by 
      unfold fee;ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ s))

structure Large (q : Arithmetic ε) (D : ℕ) (f : ScaleFees) (N : ℕ) : Prop where
  large : floor < N
  cost : ∀ n, 0 < n → n ≤ N →
    fee D*(pitch N*q.common f D n)^2*(bits N)^3 ≤ Finder.Plate.slack N

theorem cutoff (q : Arithmetic ε) (d : 0 < D) (s : f.Grows ε)
    (gap : 2*(ε+exponent D) < room) : ∃ B, ∀ N, B < N → Large q D f N := by
  have l : 0 < fee D := by unfold fee block;positivity
  obtain ⟨T,w⟩ := enough (q.common_ok f d s) gap _ l
  exact ⟨T+floor,fun N p => ⟨by omega,fun n x y => w x y (by omega)⟩⟩

end
end FastLDMI.Global.Spiral
