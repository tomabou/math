import FastLDMI.ClosedPricing.Pricer
import FastLDMI.Global.Join.Machine
import FastLDMI.Global.Concrete.Source

/-! Both the outer and the recursive controller use the same replacement. The solver and all parameters are the ones produced by the corresponding controller. -/

namespace FastLDMI.ClosedPricing
open LDMI Gliding Arbor Tier
open scoped Matrix
noncomputable section

variable {V T I K : Type}

open Global Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical

set_option synthInstance.maxSize 2300
set_option maxRecDepth 3000

variable [Field K] [DecidableEq K] {m i N u : ℕ} {data : Label m i}

def build (G : MM.Kernels) (d : ℕ) (h : Geometry m i N u data)
    (s : Margin.Settings) (e : Equipment m i K) : Global.Bank m i K :=
  let cfg := DTree.Admission.panel K (ordinal (width m i)) (ordinal i) (both m i)
    h.size.pos G data.M
  ⟨data,cfg,pricer cfg G,e.upper,e.lower.complete e.unit,N,u,s.2.2.1,d,s.2.2.2.1⟩

theorem controller_eq (P : Global.Program) (h : Geometry m i N u data)
    (s : Margin.Settings) (e : Equipment m i K) :
    build P.matrices P.degree h s e = P.controller h s e := by
  simp only [build,pricer_eq,Global.Program.controller]

theorem recursive_eq (P : Global.Concrete.Hardware) (h : Geometry m i N u data)
    (s : Margin.Settings) (e : Equipment m i K) :
    build P.kernels P.degree h s e = P.controller h s e := by
  simp only [build,pricer_eq,Global.Concrete.Hardware.controller]

end
end FastLDMI.ClosedPricing
