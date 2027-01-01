import FastLDMI.Execution.Boundary.Lower
import FastLDMI.Audit.ServiceTime.Installed

/-! # The concrete probe and update of the selected controller -/

namespace FastLDMI.Boundary
open Global Global.Concrete
set_option maxHeartbeats 240000
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500

variable {m i u N : ℕ} {data : Label m i} {K : Type} [Field K] [DecidableEq K]
    {g : Hardware} (v : g.Valid)

theorem assembled (P : Program) (h : Geometry m i N u data)
    (s : Numeric.Dynamic.Margin.Settings) (r : Finder.Tied.Source K) :
    Ready (P.controller h s (g.equipment v h r)) := by
  constructor
  · intro l t w
    exact ServiceTime.bind_pos (Spiral.stamp g.threshold N m i data.M)
      (fun a => (g.dispatch v h r a).update l t w)
  · intros
    rfl

theorem installed (P : Program) (h : Geometry m i N u data)
    (s : Numeric.Dynamic.Margin.Settings) :
    Ready (P.controller h s (Concrete.build v K N m i u data h).1) := by
  rw [Concrete.build,Nat.strongRecOn_eq]
  exact assembled v P h s _

def Productive (P : Program) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (n x y : ℕ), Ready (P.selected K n x y)

theorem hardware : Productive (g.program v) := by
  intro K _ _ n x y
  let h := shape _ (prepareDims_chosen v.positive n x y)
  exact installed v (g.program v) h (prepareDims g.degree n x y).out

open Blocking.Tree.BandInput.Swift (Reader)

theorem compiled_productive {ω : Reader} {p : TS2.Plant.Code} {v : p.Valid}
    (a : Settings ω p v) : Productive (compiled a) :=
  hardware a.property

end FastLDMI.Boundary
