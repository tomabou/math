import FastLDMI.Global.Spiral.Build
import FastLDMI.Global.Raw.Main

/-! # Dimension-independent choice of a recursive system -/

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


structure System where
  exponent : ℝ
  plan : Blueprint exponent
  bounds : Bounds plan
  degree : ℕ
  positive : 0 < degree
  threshold : ℕ
  sufficient : LargeAbove bounds degree threshold

def System.program (z : System) : Program :=
  z.plan.q.program z.positive (kit z.bounds z.positive z.sufficient)

theorem exists_program_for {T : Tied.Compiler → Prop} {R : Compressed.Catalog → Prop}
    (t : Tied.Supplies T) (r : Compressed.Supplies R) (h : 0 < ε) :
    ∃ p : System, T p.plan.tied ∧ R p.plan.ordinary ∧ p.program.PhysicallyOptimizes ε := by
  let e := min ε Spiral.room
  have p : 0 < e := lt_min h (by unfold Spiral.room;norm_num)
  obtain ⟨D,d,g⟩ := choose_degree p
  obtain ⟨z,t₀,r₀,⟨w⟩⟩ := provide_for t r (show 0 < e/8 by positivity)
  obtain ⟨B,l⟩ := cutoff z.q d (paid_cost w) (g.trans_le (min_le_right ..))
  let q : System := ⟨_,z,w,D,d,B,l⟩
  exact ⟨q,t₀,r₀,z.q.physicalOptimize d (kit_valid w d l) (grows (paid_cost w) (multiplier w B))
    (g.trans_le (min_le_left ..)) h⟩

theorem exists_program (t : Tied.Compiled) (r : Compressed.Available) (h : 0 < ε) :
    ∃ p : System, p.program.PhysicallyOptimizes ε := by
  obtain ⟨p,_,_,v⟩ := exists_program_for (Tied.free t) (Compressed.free r) h
  exact ⟨p,v⟩

end
end FastLDMI.Global.Spiral
