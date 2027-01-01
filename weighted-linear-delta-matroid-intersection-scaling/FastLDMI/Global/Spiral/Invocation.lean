import FastLDMI.Global.Spiral.Return
import FastLDMI.Global.Raw.Logged

/-! # A concrete recursive invocation assembled from installed smaller engines -/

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


def subcall (q : Arithmetic ε) (D : ℕ)
    {data : Label (rows i) i} (h : Geometry (rows i) i n u data)
    (e : Equipment (rows i) i K) (s : Margin.Settings) :=
  Raw.logger (q.scheduled h D s e)

theorem subcall_ok (q : Arithmetic ε) (d : 0 < D)
    {data : Label (rows i) i} (h : Geometry (rows i) i n u data)
    {e : Equipment (rows i) i K} (w : Installed e f data n u)
    (c : Margin.Config n data.M u (Global.ratio n) D (degreeScale D n))
    (r : Rate data.M (Margin.threshold (Global.ratio n) (degreeScale D n) u) u (slack D n))
    (t : n ≤ N) :
    ∃ j, TS2.Recursive.Logging (subcall q D h e (parameters n D)) N (pitch N)
      (Logger.chargeFor (q.driver h D e) (q.vouchers f n data.M) (q.prices f D n j)
        (slack D n) N) := by
  obtain ⟨j,o⟩ := q.cover h w c
  refine ⟨j,?_⟩
  unfold subcall
  rw [q.schedule h d e]
  exact Raw.logging_le o r (Nat.le_of_succ_le (horizon_le h.pos t)) le_rfl

end
end FastLDMI.Global.Spiral
