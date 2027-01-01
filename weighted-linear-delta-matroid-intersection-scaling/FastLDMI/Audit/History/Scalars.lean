import FastLDMI.Audit.History.Run

/-! # Interpreting a page bound at numerical scalar operations -/

open Finset LDMI Sum
namespace FastLDMI.Audit.History
open Scaling Numeric Numeric.Dispatch Numeric.Entry Numeric.Entry.StorageOps Numeric.Entry.Code
  Global Tier.Install Tier.Service Tier.Tail

set_option synthInstance.maxSize 1500

variable {m i : ℕ} {K : Type} [Field K] [DecidableEq K]
    {p : Global.Bank m i K} {v : Vouchers} {k : Global.Prices}
    {b c : Fin i → ℤ} {P : Entry.Canopy (Fin m) (Fin i) K}
    {y : Dual.Result m i (Global.Slot m i K)}
    {h : 0 < m} {W t : ℕ}

open Signed CallTree
variable {A : Dual.Instance i K} {R N : ℕ}
    {x : ChartNode m i (Global.Slot m i K)}

open Signed
variable {j : Page p} {Y : ChartNode m i (Global.Slot m i K)} {d : Fin m → ℕ}

theorem Holds.frame (g : Holds W R j)
    (u : Dual.Frame j.limits (engine p) x) :
    Box ((engine p).snap x).dual (priceBound p.n W R) ∧
    Box ((engine p).face x).chart.fee (feeCap p.n W) :=
  ⟨fun i => (u.safe.cells i).trans g.estimate.price,fun i => (u.fees i).trans g.estimate.fee⟩

theorem Holds.addition (g : Holds W R j)
    (u : Dual.Shift j.limits (engine p) x d Y) :
    (∀ a, d a ≤ shiftBound p.n W R) ∧
    ∀ a, let δ := (Engine.results x d).out.2 a
      |((engine p).snap x).dual a| ≤ (priceBound p.n W R : ℤ) ∧
      0 ≤ δ ∧ δ ≤ (shiftBound p.n W R : ℤ) ∧
      ((engine p).snap x).dual a + δ = ((engine p).snap Y).dual a ∧
      |((engine p).snap x).dual a + δ| ≤ (priceBound p.n W R : ℤ) := by
  refine ⟨fun a => Int.ofNat_le.mp ((u.width a).trans g.estimate.shift),fun a => ?_⟩
  obtain ⟨l,z,b,e,w⟩ := u.operands a
  exact ⟨l.trans g.estimate.price,z,b.trans g.estimate.shift,e,w.trans g.estimate.price⟩

theorem Holds.search (g : Holds W R j) (u : Dual.Frame j.limits (engine p) x)
    (q : Dual.DataBound j.limits b)
    (ai : Axis (Fin i)) (at₀ : Axis (Fin (width m i))) :
    let r := Gliding.Ruler.scale ai at₀ b ((engine p).face x).marks ((engine p).snap x).dual
    r.cost ≤ 40*(ai.len+at₀.len+1) ∧
    r.value ≤ ai.len * feeCap p.n W + at₀.len * priceBound p.n W R + 1 := by
  obtain ⟨_,t,e⟩ := u.threshold q ai at₀
  refine ⟨t,Int.ofNat_le.mp (e.trans ?_)⟩
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left g.estimate.fee (by omega))
    (mul_le_mul_of_nonneg_left g.estimate.price (by omega))) le_rfl

end FastLDMI.Audit.History
