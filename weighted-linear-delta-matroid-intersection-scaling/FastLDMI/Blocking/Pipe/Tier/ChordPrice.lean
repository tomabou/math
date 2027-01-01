import FastLDMI.Blocking.Pipe.Tier.ChordProgram

/-! # One charge per gate and one deferred scalar scan -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift
open Scalar.Lite

set_option synthInstance.maxSize 2500

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K} {b : Plot d D K}
    {out : z.Log y.live}


theorem chart_price (h : Curve.Balanced d)
    (w δ : ℕ) :
    65 + (8*δ+3) + (720*(2048*d.side)*w + 600*w + 3000*(d.capacity+1) +
      d.capacity*(220*(δ+1))) ≤
      10^9*(d.side*w + d.capacity*(d.levels+δ)) := by
  have n := h.localPos.trans_le (h.rank.trans h.high)
  have b : 0 < d.side := by
    have e : 0 < d.side*d.levels := h.slabs.symm ▸ n
    exact Nat.pos_of_mul_pos_right e
  have u := Nat.le_mul_of_pos_left w b
  have v := Nat.le_mul_of_pos_right d.capacity h.top
  have t := Nat.le_mul_of_pos_left δ n
  rw [←Nat.mul_assoc 720 2048, Nat.mul_assoc (720*2048), Nat.mul_left_comm d.capacity,
    Nat.mul_add d.capacity δ, Nat.mul_one, Nat.mul_add d.capacity d.levels]
  omega

theorem chart_bound (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (p : Ready z y) (v : VerifiedPeriod z.raw z.sources y.live (z.color y.live) out)
    (s : b.Encodes z.raw z.sources y.live (z.color y.live) out.colors out.winner) :
    let u := recoverChart h short z y b
    VerifiedPeriod z.raw z.sources y.live (z.color y.live)
      (revised z y.live out u.value.color) ∧
    RestorePlan.ExactResult z.raw z.sources y.live
      (revised z y.live out u.value.color) u.value.choice ∧
    u.cost ≤ 10^9*(d.side*b.size + d.capacity*(d.levels + z.table.pending.length)) := by
  obtain ⟨p₁,p₂,p₃⟩ := Chord.reconstruct_ok (rowRoom h short) z.table.pending.length
    p.guide p.hue v s
  simp only [recoverChart,length_value,p.ordinary,p.colors]
  refine ⟨p₁,p₂,?_⟩
  have t := length_time z.table.pending
  have w := chart_price h b.size z.table.pending.length
  rw [Axis.length_eq,Fintype.card_fin] at p₃
  change _ ≤ 720*(2048*d.side)*b.size + 600*b.size + 3000*(d.capacity+1) +
    d.capacity*(220*(z.table.pending.length+1)) at p₃
  scalar_charges

end BandInput.Swift

end
end FastLDMI.Blocking.Tree
