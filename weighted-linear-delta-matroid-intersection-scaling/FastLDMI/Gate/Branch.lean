import FastLDMI.Gate.Rack

/-! # Both branches of the restricted search have the original bound -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Gate
open Global Global.Spiral
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2700
set_option maxRecDepth 4600
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [DecidableEq K] {m i N M D B n x y r u t A j b : ℕ}
    {p : Bank (rows i) i K} {v : Vouchers} {k : Prices}
    {ε a c : ℝ} {q : Arithmetic ε} {f : ScaleFees}
    {data : Global.Label m i}

open Finder Cache.SizePlan

variable {z : Blueprint ε} {w : Bounds z} {s : Tied.Source K} {active : Bool}

theorem serve_branch (w : Bounds z) (d : 0 < D) (l : LargeAbove w D B)
    (r : Prior (fees w B) K N) (h : Geometry m i N u data) :
    let s := source z.q d r
    let b := decide (B<N)
    ∃ j, j+2100*N ≤ (fees w B).observe N*N*data.M ∧
      Rack.Serves (rack z h b s (Platter.pad b N*N)) (Fin m) data N
        (largeLimit N) ((fees w B).energy N) j := by
  let s := source z.q d r
  have a := enough_bottom w B
  have z₀ (b : Bool) (k : ℕ)
      (o : b = true → s.Legal N (Plate.cutoff N) (pitch N) k)
      (t : w.point b N * Platter.discount N k ≤ multiplier w B * (w.point true N+1)) :
      ∃ j, j+2100*N ≤ (fees w B).observe N*N*data.M ∧
        (rack z h b s (Platter.pad b N*N)).Serves (Fin m) data N (largeLimit N)
          ((fees w B).energy N) j := by
    obtain ⟨j,p,u⟩ := serve w a h o t
    exact ⟨j,covered w a data.large p,u⟩
  dsimp only
  by_cases e : B < N
  · rw [decide_eq_true e]
    exact z₀ true _ (fun _ => earlier z.q d a (l N e) r) (active_price w a N)
  rw [decide_eq_false e]
  exact z₀ false 0 (fun i => by contradiction) (bottom w (by omega))

end
end FastLDMI.Gate
