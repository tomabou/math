import FastLDMI.Global.Spiral.Parts

/-! # Linking the root search with the marked, lower and unit procedures -/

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

variable {g : RatesList}


def locate (g : RatesList) (A N : ℕ) := A*ceiling g N

theorem rated (q : Arithmetic ε) (g : RatesList) (a : 1 ≤ A) (N : ℕ) :
    Marked.rate q g.base (locate g A) N ≤ A*Marked.rate q g.base (ceiling g) N := by
  unfold Marked.rate
  rw [Nat.mul_add A _ (ceiling g N)]
  exact Nat.add_le_add (Nat.le_mul_of_pos_left _ a) le_rfl

theorem high_cost (q : Arithmetic ε) (g : RatesList) (a : 1 ≤ A) (N M : ℕ) :
    Marked.price (Marked.rate q g.base (locate g A) N*N*M) ≤
      (enlarged (table q g) A).observe N*N*M := by
  change 1024*(6*(_*N*M)) ≤ A*(1024*(6*Marked.rate q g.base (ceiling g) N))*N*M
  exact (Nat.mul_le_mul_left 1024 (Nat.mul_le_mul_left 6
      (Nat.mul_le_mul_right M (Nat.mul_le_mul_right N (rated q g a N))))).trans_eq
    (by ring)

end
end FastLDMI.Global.Spiral
