import FastLDMI.Global.Concrete.Parameters
import FastLDMI.Global.Concrete.Band

/-! # Physical root search and cache with no price coefficients -/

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
open Spiral
variable {x : Hardware} {s : Tied.Source K}

def Hardware.desk (z : Hardware) (m i N : ℕ) (s : Tied.Source K) :
    Platter.Desk (Point m i) K :=
  ⟨z.tied.task _ K (pointOrder m i) N s,z.tied.det _ K (pointOrder m i) N s⟩

def Hardware.plan (z : Hardware) (m i N : ℕ) (active : Bool) (s : Tied.Source K) :
    Platter.Concrete.Settings (Point m i) K := ⟨both m i,N,active,z.desk m i N s,z.kernels,z.menu⟩

def Hardware.root (z : Hardware) (v : z.Valid) (m i N : ℕ) (active : Bool) (s : Tied.Source K)
    (width : ℕ) : Plate.Process (Term m i) (Fin i) K :=
  Platter.procedure
    (Platter.Concrete.search (z.plan m i N active s) (ordinal _) (ordinal _) v.functional width)

def Hardware.raw (z : Hardware) (K : Type) [Field K] [DecidableEq K]
    (h : Geometry m i N u data) (x : Controls B N m i data.M) :
    Cache.Rig (Term m i) (Fin i) K (Depot.entries (both m i) x.fan).length where
  terms := ordinal _
  src := inl (Global.terminal h.vertex_pos i)
  axes := both m i
  ω := Depot.axis (both m i) x.fan
  mm := z.kernels
  β := 0
  γ := x.fan
  R := 2*x.scale
  M := data.M
  N := N
  a := x.scale
  b := x.levels
  baseSize := x.base
  correctSize := x.base_ok
  bands := ∅
  plan := do
    let d ← Depot.make (both m i) x.fan
    let v ← Cache.SizePlan.tags x.levels
    Pulse.join d v
  solver := fun _ => Falcon.solve x.localDepth
  seed := z.kernels.thin

theorem root_eq (p : Spiral.System) (m i N : ℕ) (a : Bool) (s : Tied.Source K)
    (w : ℕ) :
    (hardware p).root ⟨p,rfl⟩ m i N a s w = p.plan.root m i N a s w := by
  unfold Hardware.root Blueprint.root
  rw [← Platter.Concrete.search_eq]
  rfl

theorem raw_eq (p : Spiral.System) (h : Geometry m i N u data)
    (r : Controls B N m i data.M) :
    (hardware p).raw K h r = bare (p.plan.raw K h r) := rfl

omit [Field K] [DecidableEq K] [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] in
theorem resize_eq (e : n = M) (r : Cache.Rig T I K n) :
    resize e (bare r) = bare (resize e r) := by
  cases e
  rfl

end
end FastLDMI.Global.Concrete
