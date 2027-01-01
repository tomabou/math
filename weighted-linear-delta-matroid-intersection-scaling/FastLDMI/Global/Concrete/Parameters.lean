import FastLDMI.Global.Concrete.Ordinary
import FastLDMI.Global.Concrete.Tied
import FastLDMI.Global.Concrete.Search
import FastLDMI.Global.Spiral

/-! # The finite parameters of the uniform program -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Concrete
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical Finder
noncomputable section

set_option synthInstance.maxSize 2300
set_option maxRecDepth 3000
variable {K : Type} [Field K] [DecidableEq K] {m i n u N D M B : ℕ} {data : Label m i}
  {T I : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]

open Blocking.Tree.BandInput.Swift (Reader)

/-- A degree and cutoff, together with fixed finite tables of integer
coefficients and scheduling constants. No function of the input field,
number of elements or weights is a parameter of the program. -/
structure Parameters where
  degree : ℕ
  threshold : ℕ
  kernels : MM.Kernels
  menu : MM.Bank
  ordinary : Regular
  tied : MM.Kernels

/-- An internal bundle obtained by expanding the two templates. -/
structure Hardware where
  degree : ℕ
  threshold : ℕ
  kernels : MM.Kernels
  menu : MM.Bank
  ordinary : Compressed.Catalog
  tied : Tied.Compiler

def Parameters.fill (x : Parameters) (ω : Reader) (p : TS2.Plant.Code) (v : p.Valid) : Hardware :=
  ⟨x.degree,x.threshold,x.kernels,x.menu,x.ordinary.catalog ω,
    TS2.Stitch.compiler p v (TS2.Rates.family x.tied)⟩

def hardware (s : Spiral.System) : Hardware :=
  ⟨s.degree,s.threshold,s.plan.q.kernels,s.plan.menu,s.plan.ordinary,s.plan.tied⟩

/-- A proof that the recursive calls are in their legal domains. The
analysis is never consulted by the program, including its subroutines. -/
def Hardware.Valid (x : Hardware) : Prop := ∃ s, x = hardware s

theorem Hardware.Valid.functional {x : Hardware} (v : x.Valid) :
    Platter.Concrete.Functional x.ordinary := by
  obtain ⟨s,rfl⟩ := v
  exact Platter.Concrete.functional s.plan.certified

theorem Hardware.Valid.positive {x : Hardware} (v : x.Valid) : 0 < x.degree := by
  obtain ⟨s,rfl⟩ := v
  exact s.positive

end
end FastLDMI.Global.Concrete
