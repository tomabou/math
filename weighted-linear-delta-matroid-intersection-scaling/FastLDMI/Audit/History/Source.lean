import FastLDMI.Audit.History.Padding

/-! # History at the original skew input

The pre/post processing runs on the original programs. The duration
includes both wrappers, the reservation and the optimizer. The proofs do
not query a second run to obtain the prices or the clock. -/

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

include bank room pos eq rate

theorem skew (hj : IsSkew J) :
    q.n ≤ (256*421) * inputSize n x y ∧
    ∃ c : Costs n x y, (∀ i, values (problem J) i = (c i : ℚ)) ∧
      ValidInput (matrix (problem J)) c (1 + dim n x y * maxWeight J) ∧
      ∀ z total, Exec (runStorage (Raw.storage h q) (Raw.machine q) h k₀ small) J z total ↔
        ∃ b u,
          (∃! l, Recorded h q (matrix (problem J)) l (matrix (problem J),q.n,c) b u ∧
             Checked q (maxWeight J) l) ∧
          z = Reduction.output J (decodeBits (problem J) b) ∧
          total = Reduction.duration J (decodeBits (problem J) b)
            (finish (problem J) b (22+u+1)) := by
  obtain ⟨c,prices,ok⟩ := guaranteed (Reduction.valid hj)
  refine ⟨dimension small eq,c,prices,ok,?_⟩
  intro z total
  rw [Reduction.exec_iff]
  let inner := reserved (n:=n) (x:=x) (y:=y) ((Raw.storage h q).entries h)
    (Raw.machine q) k₀ small
  constructor
  · rintro ⟨a,s,g,rfl,rfl⟩
    obtain ⟨b,t,r,rfl,rfl⟩ := (stage_equiv inner prices).mp g
    obtain ⟨u,p,rfl⟩ := (reserved_history bank h room small pos eq rate ok).mp r
    exact ⟨b,u,p,rfl,rfl⟩
  rintro ⟨b,u,p,rfl,rfl⟩
  refine ⟨_,_,?_,rfl,rfl⟩
  exact (stage_equiv inner prices).mpr ⟨b,22+u+1,
    (reserved_history bank h room small pos eq rate ok).mpr ⟨u,p,rfl⟩,rfl,rfl⟩

end FastLDMI.Audit.History
