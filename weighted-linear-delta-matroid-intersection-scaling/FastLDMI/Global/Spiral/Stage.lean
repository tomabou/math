import FastLDMI.Global.Spiral.Limit

/-! # The term paying for a smaller problem appears linearly -/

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


theorem scaled_digit {w z : ℕ} (a : 1 ≤ A) (b : z ≤ A*w) (n M u : ℕ) :
    Engine.digitCost n M u z ≤ A*Engine.digitCost n M u w := by
  unfold Engine.digitCost
  have i : 190000 + 2*z ≤ A*(190000+2*w) := by
    rw [Nat.mul_add,Nat.mul_left_comm A 2]
    omega
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ i))).trans_eq
    (by ring)

theorem scaled_stage {w z : ℕ} (a : 1 ≤ A) (b : z ≤ A*w) (n M u b₁ b₂ b₃ : ℕ) :
    stageCost n M u z b₁ b₂ b₃ + 1024*n ≤ A*(stageCost n M u w b₁ b₂ b₃ + 1024*n) := by
  let d := Entry.StorageOps.cost n b₁ b₂ + (b₃+2+2+4+1) + 1 + 1 + 1024*n
  have h : d ≤ A*d := Nat.le_mul_of_pos_left d a
  have x (z : ℕ) : stageCost n M u z b₁ b₂ b₃+1024*n = d+Engine.digitCost n M u z := by
    unfold d stageCost
    omega
  rw [x,x,Nat.mul_add]
  exact Nat.add_le_add h (scaled_digit a b n M u)

def enlarged (f : ScaleFees) (A : ℕ) : ScaleFees :=
  ⟨fun N => A*f.observe N, f.energy, f.move, f.lift⟩

theorem grows (s : f.Grows ε) (A : ℕ) : (enlarged f A).Grows ε :=
  ⟨s.observe.factor A,s.energy,s.move,s.lift⟩

theorem ratio_bound (q : Arithmetic ε) (f : ScaleFees) (D n : ℕ) (a : 1 ≤ A) :
    7*q.coefficient (enlarged f A) D n ≤ A*(7*q.coefficient f D n) := by
  unfold Arithmetic.coefficient enlarged
  dsimp only
  rw [Nat.mul_left_comm A]
  apply Nat.mul_le_mul_left
  simp only [Nat.mul_add]
  have i := Nat.le_mul_of_pos_left (7100100*q.exchange n) a
  have l := Nat.le_mul_of_pos_left (f.move n) a
  have r := Nat.le_mul_of_pos_left (f.lift n) a
  have t := Nat.le_mul_of_pos_left (q.lowPrice D n) a
  have s := Nat.le_mul_of_pos_left (meterRate (largeLimit n) (f.energy n)) a
  omega

theorem fixed_rate (q : Arithmetic ε) (f : ScaleFees) (d : 0 < D) (h : Geometry m i n u data)
    (a : 1 ≤ A) :
    stageCost n data.M (slack D n) (7*q.coefficient (enlarged f A) D n)
      (installCost n) (extractCost n) (readCost i) + 1024*n ≤
        A*(10^18*bundle (q.common f D n) n data.M) :=
  (scaled_stage a (ratio_bound q f D n a) ..).trans
    (Nat.mul_le_mul_left _ (q.endpoints f h d).stage)

end
end FastLDMI.Global.Spiral
