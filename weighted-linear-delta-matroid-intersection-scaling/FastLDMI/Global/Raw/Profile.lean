import FastLDMI.Global.Raw.Transfer

/-! # The same size and budget after erasing labels -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Raw
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N D n h u α f : ℕ}
    {v : Vouchers} {k : Prices}
    {ε a c : ℝ} {G : MM.Kernels}


set_option maxHeartbeats 550000

variable {x y W k₀ r : ℕ} {q : Bank m (labels n x y) K} {δ : ℝ}

theorem guarantees (w : Covered q v k)
    (h : 0 < m) (room : 2 * labels n x y + 2 ≤ m)
    (small : k₀ ≤ 256) (pos : 0 < k₀) (eq : q.n = k₀ * dim n x y)
    (rate : Rate q.data.M q.cut q.scale f)
    (rates : Rates q.n q.data.M f (7*weightPrice v k)
      (installCost q.n) (extractCost q.n) (readCost (labels n x y)) u)
    (profile : Profile u q.n r a δ) (gap : 2*δ < ε)
    {J : IntegerInput n x y K} (hj : IsSkew J) :
    Guaranteed (runStorage (storage h q) (machine q) h k₀ small) J (constant r a δ ε) ε := by
  obtain ⟨t,z⟩ := correct w h room small pos eq rate hj
  refine ⟨t,?_⟩
  intro i j x
  obtain ⟨o,l⟩ := z i j x
  exact ⟨o,(Nat.cast_le.mpr l).trans (standard rates profile gap pos small eq _)⟩

def backend (q : Arithmetic ε) (k : Kit) (K : Type) [Field K] [DecidableEq K]
    (n x y D : ℕ) (s : Margin.Settings)
    (c : Margin.Chosen (size (labels n x y)) D 300 s) :
    Backend n x y K :=
  let i := labels n x y
  let h := shape i c
  let e := k K (rows i) i (size i) s.2.1 _ h
  let p := q.scheduled h D s e
  ⟨rows i,64,Page (rows i) i K,h.vertex_pos,by decide,
    storage h.vertex_pos p,machine p⟩

end
end FastLDMI.Global.Raw
