import FastLDMI.Audit.History.Prepare

/-! # Inserting the exact raw history after paid scalar reservation -/

open LDMI Finset
namespace FastLDMI.Audit.History
open Reduction Reduction.Physical Scaling Numeric Global Numeric.Dispatch
open Reduction.Padding.Edit

set_option synthInstance.maxSize 2300
set_option maxRecDepth 2700
set_option maxHeartbeats 980000

variable {K : Type} [Field K] [DecidableEq K] {n x y W : ℕ}
    {m k₀ f t : ℕ} {v : Vouchers} {k : Prices}
    {q : Global.Bank m (labels n x y) K}
    {c : Costs n x y} {P : Parity n x y K} {J : IntegerInput n x y K}

variable (bank : Covered q v k) (h : 0 < m) (room : 2*labels n x y+2 ≤ m)
    (small : k₀ ≤ 256) (pos : 0 < k₀) (eq : q.n = k₀ * dim n x y)
    (rate : Rate q.data.M q.cut q.scale f)

include bank room pos eq rate in
theorem reserved_history {A : X n x y K}
    (ok : ValidInput A c (1 + dim n x y * W)) {b : Bits n x y} :
    reserved (n:=n) (x:=x) (y:=y) ((Raw.storage h q).entries h)
      (Raw.machine q) k₀ small (A,dim n x y,c) b t ↔
      ∃ u, (∃! l, Recorded h q A l (A,q.n,c) b u ∧ Checked q W l) ∧ t = 22 + u + 1 := by
  have fits : ∀ i, (c i).natAbs ≤ sourceBound q.n W := by
    intro i
    exact (ok.bounded i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by
      rw [eq]
      simpa using Nat.mul_le_mul_right (dim n x y) pos)) _)
  rw [reserved_iff (C:=(Raw.storage h q).entries h) (E:=Raw.machine q) small eq]
  exact exists_congr fun _ => and_congr
    (native bank room rate ok.alternating ⟨_,ok.all⟩ ok.zeroBlock fits) Iff.rfl

include small eq in
omit [Field K] [DecidableEq K] in
theorem dimension : q.n ≤ (256 * 421) * inputSize n x y := by
  rw [eq,Nat.mul_assoc]
  exact Nat.mul_le_mul small (dim_bound n x y)

end FastLDMI.Audit.History
