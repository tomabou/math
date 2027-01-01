import FastLDMI.Global.Concrete.Source

/-! # The recursive program over fixed finite tables -/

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

variable {x : Hardware} (v : x.Valid)

theorem refinement (s : Spiral.System) (h : Geometry m i N u data)
    (r : Prior (hardware s) K N) :
    (hardware s).equipment ⟨s,rfl⟩ h (source ⟨s,rfl⟩ r) =
      reduced (s.program.equipment K m i N u data h) := by
  rw [equipment_eq,source_eq]
  change _ = reduced (Spiral.build s.bounds s.positive s.sufficient K N m i u data h).1
  rw [Spiral.build,Nat.strongRecOn_eq]
  rfl

def step (K : Type) [Field K] [DecidableEq K] (N : ℕ) (r : Prior x K N) :
    AtSize x K N := fun _ _ _ _ h =>
  ⟨x.equipment v h (source v r),by
    intro s e
    subst x
    exact refinement s h r⟩

def build (K : Type) [Field K] [DecidableEq K] (N : ℕ) : AtSize x K N :=
  Nat.strongRecOn (motive:=AtSize x K) N (step v K)

/-- The program has no real parameters, price schedules, or costs
supplied by its caller. -/
def Hardware.program (x : Hardware) (v : x.Valid) : Program :=
  ⟨x.degree,v.positive,x.kernels,fun K _ _ m i N u data h =>
    (build v K N m i u data h).1⟩

theorem program_eq (s : Spiral.System) :
    (hardware s).program ⟨s,rfl⟩ = cleared s.program := by
  have e : ((hardware s).program ⟨s,rfl⟩).equipment = (cleared s.program).equipment := by
    funext K _ _ m i N u data h
    exact (build (x:=hardware s) ⟨s,rfl⟩ K N m i u data h).2 s rfl
  exact congrArg (Program.mk s.degree s.positive s.plan.q.kernels) e

theorem valid_optimizes (s : Spiral.System) (ε : ℝ) :
    ((hardware s).program ⟨s,rfl⟩).PhysicallyOptimizes ε ↔
      s.program.PhysicallyOptimizes ε := by
  rw [program_eq,optimizes_eq]

end
end FastLDMI.Global.Concrete
