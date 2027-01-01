import FastLDMI.Global.Join.Core

/-! # Charging the fixed and low engines under the same settings -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
noncomputable section

set_option synthInstance.maxSize 1800
variable {K : Type} [Field K] [DecidableEq K] {m i N D n x y r κ δ : ℕ}
    {p : Bank m i K} {v : Vouchers} {k : Prices}
    {T I W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [DecidableEq W]
    {ε a b c d : ℝ} {G : MM.Kernels}

set_option maxHeartbeats 450000

variable {data : Label m i} {u : ℕ}

namespace Arithmetic
variable (q : Arithmetic ε)

theorem lower (h : Geometry m i N u data) (e : Equipment m i K)
    (s : Margin.Config N data.M u (ratio N) D (degreeScale D N))
    (B : HeapTree (width m i) m)
    (Z : SiteGrid (Term m i) (Fin i) (Fin m)) :
    Lower.Spec (q.solver h) (q.driver h D e).pricer N u (q.exchange N)
      (q.basePrice N*N*data.M) (ratio N) D (degreeScale D N)
      (site (twice B) Z) := by
  have r := q.ready (K:=K) h
  obtain ⟨a,b,c⟩ := q.fuel_bounds N
  have room : Fintype.card (Fin i) + Fintype.card (Fin i) ≤ Fintype.card (Term m i) := by
    simpa only [Term,Fintype.card_fin] using h.labels
  refine ⟨r,?_,s⟩
  exact Tier.Readings.repairs r (Gliding.Weak.supply N q.fleet)
    (External.available q.valid a b c data.M 4) (ratio_ok N) room
    (Gliding.Numeral.strong _ _) (q.budget N data.M) (q.base h)

theorem cover (h : Geometry m i N u data) {f : ScaleFees} {e : Equipment m i K}
    (p : Installed e f data N u)
    (s : Margin.Config N data.M u (ratio N) D (degreeScale D N)) :
    ∃ j, Covered (q.driver h D e) (q.vouchers f N data.M) (q.prices f D N j) := by
  obtain ⟨j,price,w⟩ := p.high
  refine ⟨j,⟨h.four,h.storage,h.pos,h.terms,h.capacity,?_,h.size.cover,h.size.height⟩,
    rfl,limit_adequate N,q.allowed h,p.widths.complete e.unit (Nat.le_add_right ..),
    p.travel.complete p.unit,p.preserves,w,q.lower h e s,price,(q.low_exact D N data.M).le⟩
  simpa only [Fintype.card_fin] using h.pairs

end Arithmetic

end
end FastLDMI.Global
