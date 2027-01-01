import FastLDMI.Global.Spiral.Stamp

/-! # The two branches of the recursive budget -/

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

open Finder Cache.SizePlan

variable {z : Blueprint ε} {w : Bounds z} {s : Tied.Source K} {active : Bool}


def multiplier (w : Bounds z) (B : ℕ) :=
  (∑ i ∈ range (B+1), w.point false i * Platter.discount i 0) + 2

theorem enough_bottom (w : Bounds z) (B : ℕ) : 2 ≤ multiplier w B := Nat.le_add_left .. 

theorem bottom (w : Bounds z) (h : N ≤ B) :
    w.point false N * Platter.discount N 0 ≤ multiplier w B * (w.point true N + 1) := by
  apply le_trans _ (Nat.le_mul_of_pos_right (multiplier w B) (Nat.succ_pos _))
  exact (single_le_sum (f:=fun i => w.point false i * Platter.discount i 0)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : N < B+1))).trans
    (Nat.le_add_right ..)

theorem active_price (w : Bounds z) (a : 2 ≤ A) (N : ℕ) :
    w.point true N * Platter.discount N (returnRate A N) ≤ A * (w.point true N + 1) := by
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul (discount a N) (Nat.le_succ _)

def LargeAbove (w : Bounds z) (D B : ℕ) :=
  ∀ n, B < n → Large z.q D (paid w) n

abbrev fees (w : Bounds z) (B : ℕ) := enlarged (paid w) (multiplier w B)

theorem branch_cost (w : Bounds z) (d : 0 < D) (l : LargeAbove w D B)
    (r : Prior (fees w B) K N) (h : Geometry m i N u data) :
    let s := source z.q d r
    let b := decide (B<N)
    ∃ j, j+2100*N ≤ (fees w B).observe N*N*data.M ∧
      Rack.Serves (z.rack h b s (Platter.pad b N*N)) (Fin m) data N
        (largeLimit N) ((fees w B).energy N) j := by
  let s := source z.q d r
  have a := enough_bottom w B
  have z₀ (b : Bool) (k : ℕ)
      (o : b = true → s.Legal N (Plate.cutoff N) (pitch N) k)
      (t : w.point b N * Platter.discount N k ≤ multiplier w B * (w.point true N+1)) :
      ∃ j, j+2100*N ≤ (fees w B).observe N*N*data.M ∧
        (z.rack h b s (Platter.pad b N*N)).Serves (Fin m) data N (largeLimit N)
          ((fees w B).energy N) j := by
    obtain ⟨j,p,u⟩ := served w a h o t
    exact ⟨j,covered w a data.large p,u⟩
  dsimp only
  by_cases e : B < N
  · rw [decide_eq_true e]
    exact z₀ true _ (fun _ => earlier z.q d a (l N e) r) (active_price w a N)
  rw [decide_eq_false e]
  exact z₀ false 0 (fun i => by contradiction) (bottom w (by omega))

end
end FastLDMI.Global.Spiral
