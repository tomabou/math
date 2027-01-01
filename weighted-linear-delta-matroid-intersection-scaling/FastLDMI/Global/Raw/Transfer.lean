import FastLDMI.Global.Raw.Store
import FastLDMI.Global.Join.Solve

/-! # The public input and output of a physical execution -/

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


set_option maxRecDepth 2500
set_option maxHeartbeats 550000

variable {x y W k₀ r : ℕ} {q : Bank m (labels n x y) K} {δ : ℝ}
theorem solves (w : Covered q v k)
    (h : 0 < m) (room : 2 * labels n x y + 2 ≤ m)
    (small : k₀ ≤ 256) (pos : 0 < k₀) (eq : q.n = k₀ * dim n x y)
    (rate : Rate q.data.M q.cut q.scale f) {A : X n x y K}
    (alt : Alt A) (all : Complete A univ) (z : First.isolated A)
    {c : Costs n x y} (hc : ∀ i, (c i).natAbs ≤ sourceBound (dim n x y) W) :
    Solves (reserved (n:=n) (x:=x) (y:=y) ((storage h q).entries h) (machine q) k₀ small) A c
      (23 + driverCost q.n W (stageCost q.n q.data.M f (7*weightPrice v k)
        (installCost q.n) (extractCost q.n) (readCost (labels n x y)))) := by
  have fits : ∀ i, (c i).natAbs ≤ sourceBound q.n W := by
    intro i
    exact (hc i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by
      rw [eq]
      simpa using Nat.mul_le_mul_right (dim n x y) pos)) _)
  obtain ⟨v₀,r,run,opt,cost⟩ := optimize (mounts h q) (w.supply h room) h
    (fixed w h) rate alt ⟨_,all⟩ z c fits
  change r ≤ driverCost q.n W (stageCost q.n q.data.M f (7*weightPrice v k)
        (installCost q.n) (extractCost q.n) (readCost (labels n x y))) at cost
  constructor
  · refine ⟨(v₀,22+r+1),(reserved_iff (C:=(storage h q).entries h) (E:=machine q) small eq).mpr ⟨r,(run v₀ r).mpr ⟨rfl,rfl⟩,rfl⟩,?_⟩
    rintro ⟨a,s⟩ e
    obtain ⟨p,l,z⟩ := (reserved_iff (C:=(storage h q).entries h) (E:=machine q) small eq).mp e
    obtain ⟨first,second⟩ := (run a p).mp l
    exact Prod.ext first (by simpa [second] using z)
  · intro a s e
    obtain ⟨p,l,z⟩ := (reserved_iff (C:=(storage h q).entries h) (E:=machine q) small eq).mp e
    obtain ⟨rfl,rfl⟩ := (run a p).mp l
    exact ⟨opt,by omega⟩

theorem correct (w : Covered q v k)
    (h : 0 < m) (room : 2 * labels n x y + 2 ≤ m)
    (small : k₀ ≤ 256) (pos : 0 < k₀) (eq : q.n = k₀ * dim n x y)
    (rate : Rate q.data.M q.cut q.scale f)
    {J : IntegerInput n x y K} (hj : IsSkew J) :
    Reduction.Correct (runStorage (storage h q) (machine q) h k₀ small) J
      (totalBound (inputSize n x y) (maxWeight J) q.n q.data.M f (7*weightPrice v k)
        (installCost q.n) (extractCost q.n) (readCost (labels n x y))) := by
  apply transfer hj
  intro A c ok
  exact solves w h room small pos eq rate ok.alternating ok.all ok.zeroBlock ok.bounded

end
end FastLDMI.Global.Raw
