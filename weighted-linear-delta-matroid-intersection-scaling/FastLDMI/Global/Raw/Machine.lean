import FastLDMI.Global.Raw.Refine

/-! # Only physical registers are passed to and returned from a command -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Raw
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N D n h u α f : ℕ}
    {q : Bank m i K} {v : Vouchers} {k : Prices}
    {ε a c : ℝ} {G : MM.Kernels}


abbrev Page (m i : ℕ) (K : Type) := Runtime (Fin (width m i)) (Fin i) K (Fin m)

/-- The numerical dispatcher reads the live mask and two response
arrays. Other projections of the abstract view are never used by its
execution rules. The live bits are read directly from memory. -/
def screen (m i : ℕ) (K : Type) [Field K] :
    Views (Fin (width m i)) (Fin m) (Fin i) K (Page m i K) where
  face x := ⟨⟨0,x.mem.active,0,0⟩,∅,fun _ => Mark.restart 0⟩
  size x := x.scratch.getD 0
  answer x := x.scratch.getD 0
  ok _ _ := True

def machine (p : Bank m i K) : ChartEngine m i K (Page m i K) where
  views := screen m i K
  op x := execute p x.1.1 x.2 x.1.2
  data := p.data
  n := p.n
  Q := p.cut

theorem active (p : Bank m i K) (x : ChartNode m i (Slot m i K))
    (s : Guard (engine p) x.raw) :
    (machine p).live (lower Labeled.raw x) = (engine p).live x := by
  obtain ⟨B,s⟩ := s
  have e : Stored B x.raw := s
  exact congrArg Memory.active e.mounted.1

theorem maps (p : Bank m i K) :
    Maps (restrict (engine p)) (machine p) Labeled.raw (Guard (engine p)) where
  call h := ⟨h.1.1,h.2⟩
  live := active p _
  answer _ := rfl
  sizes _ := rfl
  data := rfl
  n := rfl
  cut := rfl

theorem deterministic (w : Covered q v k) : Numeric.Deterministic (machine q).op := by
  rintro ⟨⟨B,r⟩,z⟩ x y f g u t
  have j : Action.Unique (execute q B z r) := by
    apply Action.Unique.chain
    · apply Action.unique_calc
    intro l
    exact command_det (cpu:=q) w.major w.widths w.moves B l r
  exact j u t

end
end FastLDMI.Global.Raw
