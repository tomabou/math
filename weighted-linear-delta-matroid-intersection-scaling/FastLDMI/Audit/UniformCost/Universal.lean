import FastLDMI.Audit.UniformCost.Scheme
import FastLDMI.Global.Concrete.Settings

/-! # Reusing the same cutoff, schedules, arithmetic tables and global constant

The numerical witness `Scheme` has already been constructed. Neither this
argument nor the emitted finite parameters and real bound are selected
using the implementations in `specialize`. -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.UniformCost
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical Global
noncomputable section
set_option synthInstance.maxSize 2300
set_option maxRecDepth 3000
open Global.Finder Global.Spiral Global.Cache.SizePlan

open Global.Concrete (Parameters Hardware)
open Blocking.Tree.BandInput.Swift (Reader Available)
variable {a ε C : ℝ}

theorem run_of_system (y : Spiral.System) (p : Fixed y.program ε C) :
    Fixed ((Concrete.hardware y).program ⟨y,rfl⟩) ε C := by
  rw [Concrete.program_eq]
  simp only [Fixed,Concrete.physical_eq]
  exact p

theorem run_of_eq (x : Hardware) (y : Spiral.System) (e : x = Concrete.hardware y)
    (p : Fixed y.program ε C) : ∃ hp : x.Valid, Fixed (x.program hp) ε C := by
  subst x
  exact ⟨⟨y,rfl⟩,run_of_system y p⟩

namespace Scheme
variable (s : Scheme ε) {r : Compressed.Catalog} {t : Tied.Compiler}

def hardware (r : Compressed.Catalog) (t : Tied.Compiler) : Hardware :=
  ⟨s.degree,s.threshold,s.offer.frame.q.kernels,s.offer.frame.menu,r,t⟩

def system (o : Compressed.Uniform r s.offer.frame.constant s.slack)
    (w : WeightedAt t s.offer.frame.service) : Spiral.System :=
  ⟨s.slack,s.offer.frame.plan t o,s.offer.frame.bounds o w,
    s.degree,s.positive,s.threshold,s.large⟩

theorem standard (o : Compressed.Uniform r s.offer.frame.constant s.slack)
    (w : WeightedAt t s.offer.frame.service) :
    Fixed (s.system o w).program ε s.bound :=
  s.applies _ (kit_valid (s.offer.frame.bounds o w) s.positive s.large)

/-- Applies to *arbitrary* subordinate solvers that meet the stated fixed
contracts. The ordinary catalog and weighted compiler need not originate
from the specific templates in `Parameters.fill`. -/
theorem generic (o : Compressed.Uniform r s.offer.frame.constant s.slack)
    (w : WeightedAt t s.offer.frame.service) :
    ∃ hp : (s.hardware r t).Valid, Fixed ((s.hardware r t).program hp) ε s.bound :=
  run_of_eq (s.hardware r t) (s.system o w) rfl (s.standard o w)

end Scheme

open TS2

theorem weighted_at (q : Global.Arithmetic (a/2)) (p : Plant.Code) (v : p.Valid) :
    WeightedAt (Stitch.compiler p v (Rates.family q.kernels)) (tariff q) := by
  intro V K _ _ _ _ ι N H c s k m u i j x
  exact Stitch.verified v ((Rates.Growth.account q pitch s).valid K c (x.trans k))
    u j s V ι x k

/-- The implementation-dependent certificate is the only existential here.
The inputs of both projections `params` and `bound` are just `s`. -/
theorem specialize (s : Scheme ε) (ω : Reader) (sw : Available ω)
    (p : Plant.Code) (v : p.Valid) :
    ∃ hp : (s.params.fill ω p v).Valid,
      Fixed ((s.params.fill ω p v).program hp) ε s.bound := by
  have w : WeightedAt (Stitch.compiler p v (Rates.family s.offer.tied.kernels))
      s.offer.frame.service := by
    rw [s.offer.service]
    exact weighted_at s.offer.tied p v
  exact s.generic (s.offer.regular ω sw) w

theorem uniform (h : 0 < ε) :
    ∃ (z : Parameters) (C : ℝ), 0 < C ∧
      ∀ ω : Reader, Available ω → ∀ (p : Plant.Code) (v : p.Valid),
        ∃ hp : (z.fill ω p v).Valid, Fixed ((z.fill ω p v).program hp) ε C := by
  obtain ⟨s⟩ := Scheme.exists_of_pos h
  exact ⟨s.params,s.bound,s.bound_pos,specialize s⟩

end
end FastLDMI.UniformCost
