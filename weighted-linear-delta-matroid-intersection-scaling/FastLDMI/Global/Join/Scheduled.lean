import FastLDMI.Global.Join.Growth

/-! # Feeding the dimension-dependent settings to the engine -/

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

open Reduction.Physical

namespace Arithmetic

/-- The hardware receives all numerical choices from the setup pass. -/
def scheduled (q : Arithmetic ε) {u : ℕ} {data : Label m i}
    (h : Geometry m i N u data) (D : ℕ) (s : Margin.Settings)
    (e : Equipment m i K) : Bank m i K :=
  ⟨data,q.solver h,Tier.Readings.pricer (q.solver h) (Gliding.Weak.program q.kernels.menu)
    (External.patch q.kernels 4),e.upper,e.lower.complete e.unit,N,u,s.2.2.1,D,s.2.2.2.1⟩

theorem schedule (q : Arithmetic ε) {u : ℕ} {data : Label m i}
    (h : Geometry m i N u data) (d : 0 < D) (e : Equipment m i K) :
    q.scheduled h D (parameters N D) e = q.driver h D e := by
  unfold scheduled driver
  erw [(chosen h.pos d).ratio]
  rfl

/-- Use the public dimensions and a certified setup result to instantiate
the engine. The proof argument supplies positive array sizes only. -/
def backend (q : Arithmetic ε) (k : Kit) (K : Type) [Field K] [DecidableEq K]
    (n x y D : ℕ) (s : Margin.Settings)
    (c : Margin.Chosen (size (labels n x y)) D 300 s) :
    Backend n x y K :=
  let i := labels n x y
  let h := shape i c
  let e := k K (rows i) i (size i) s.2.1 _ h
  let p := q.scheduled h D s e
  ⟨rows i,64,Slot (rows i) i K,h.vertex_pos,by decide,
    programs h.vertex_pos p,engine p⟩

theorem control (h : 0 < N) (d : 0 < D) :
    let s := parameters N D
    Margin.Config N s.1 s.2.1 (ratio N) D (degreeScale D N) ∧
    Rate s.1 (Margin.threshold (ratio N) (degreeScale D N) s.2.1) s.2.1
      (slack D N) := by
  have c := chosen h d
  have f := c.bound
  have r := c.rate
  rw [c.ratio] at f
  rw [c.cut,c.ratio] at r
  exact ⟨f,r⟩

end Arithmetic

end
end FastLDMI.Global
