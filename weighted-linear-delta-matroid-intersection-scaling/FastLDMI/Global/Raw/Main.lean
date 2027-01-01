import FastLDMI.Global.Raw.Controller

/-! # The physical integer theorem including setup -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N D n h u α : ℕ}
    {v : Vouchers} {k : Prices}
    {ε a c : ℝ} {G : MM.Kernels}


set_option maxHeartbeats 550000

variable {x y W k₀ r : ℕ} {δ : ℝ}
set_option maxRecDepth 3000


theorem Arithmetic.physicalOptimize (q : Arithmetic a) (d : 0 < D)
    {z : Kit} {f : ScaleFees} (installed : z.Valid f) (paid : f.Grows a)
    (gap : 2*(a+exponent D) < ε) (pos : 0 < ε) :
    (q.program d z).PhysicallyOptimizes ε := by
  let P := q.program d z
  obtain ⟨r,A,g⟩ := q.common_ok f d paid
  let c := constant r A (a+exponent D) ε
  have t : 0 < c := constant_pos r (g 1 (by decide)).positive gap
  refine ⟨allowance P.degree+c,add_pos_of_nonneg_of_pos (allowance_nonneg _) t,?_⟩
  intro K _ z₀ test n x y J hj
  letI := test.equality
  have ok : Guaranteed (P.pages K n x y).task J c ε :=
    Raw.delivered q installed d n x y (prepareDims_chosen d n x y) rfl
      (g _ (positive _)) gap hj
  obtain ⟨run,res⟩ := ok
  refine ⟨P.finish (test:=test) run,?_⟩
  rintro v t ⟨l,b,rfl⟩
  obtain ⟨ok,cost⟩ := res v l b
  refine ⟨ok,?_⟩
  rw [Nat.cast_add,add_mul,add_mul]
  exact add_le_add (start_time P.positive n x y (maxWeight J) pos) cost

end
end FastLDMI.Global
