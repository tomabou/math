import FastLDMI.Global.Concrete.Physical
import FastLDMI.Global.Concrete.Dispatch

/-! # Metered physical execution is insensitive to erasure -/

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

def reduced (e : Equipment m i K) : Equipment m i K :=
  { e with upper := clear e.upper }

def cleared (p : Program) : Program :=
  { p with equipment := fun K _ _ m i N u data h => reduced (p.equipment K m i N u data h) }

theorem controller_eq (p : Program) (h : Geometry m i N u data)
    (s : Margin.Settings) (e : Equipment m i K) :
    (cleared p).controller h s (reduced e) = clean (p.controller h s e) := rfl

theorem pages_eq (p : Program) : (cleared p).pages = p.pages := by
  funext K _ _ n x y
  unfold Program.pages
  dsimp only
  have e (K : Type) [Field K] [DecidableEq K] (m i N u : ℕ) (data : Label m i)
      (h : Geometry m i N u data) :
      (cleared p).equipment K m i N u data h = reduced (p.equipment K m i N u data h) := rfl
  simp only [e,controller_eq,machine_eq,storage_eq]
  rfl

theorem physical_eq (p : Program) {K : Type} [Field K] {z : K → Bool} (test : ZeroOracle z)
    {x y : ℕ} (J : IntegerInput n x y K) (s : LDMI.Result n x y) (t : ℕ) :
    (cleared p).Physical test J s t ↔ p.Physical test J s t := by
  unfold Program.Physical
  rw [pages_eq]
  rfl

theorem optimizes_eq (p : Program) (ε : ℝ) :
    (cleared p).PhysicallyOptimizes ε ↔ p.PhysicallyOptimizes ε := by
  simp only [Program.PhysicallyOptimizes,physical_eq]

def Hardware.equipment (x : Hardware) (v : x.Valid) (h : Geometry m i N u data)
    (s : Tied.Source K) : Equipment m i K :=
  ⟨x.device v h s,Gliding.Convoy.program x.kernels K m i N u data h,unitMotion x.kernels h⟩

theorem equipment_eq (p : Spiral.System) (h : Geometry m i N u data) (s : Tied.Source K) :
    (hardware p).equipment ⟨p,rfl⟩ h s =
      reduced (p.plan.equipment p.threshold h s) := by
  unfold Hardware.equipment
  rw [device_eq]
  rfl

end
end FastLDMI.Global.Concrete
