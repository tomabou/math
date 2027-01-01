import FastLDMI.Audit.FiniteCargo.Racks
import FastLDMI.CellAudit.Selected

/-! The actual hardware resolves a resized cache rig and stages the corresponding controller. Its public geometry gives a width of at least two, so no extra columns are needed. -/

namespace FastLDMI.FiniteCargo
open LDMI LDMI.Check Global Global.Cache Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch
open Numeric.Dynamic Global.Spiral Global.Concrete Global.Finder
noncomputable section

set_option synthInstance.maxSize 2300
set_option maxRecDepth 3000
variable {K : Type} [Field K] [DecidableEq K] {m i u N b : ℕ} {data : Label m i}

def selectedRig (g : Hardware) (K : Type) [Field K] [DecidableEq K]
    (h : Geometry m i N u data) :=
  let x := (stamp g.threshold N m i data.M).val
  resize x.slots_ok (g.raw K h x)

theorem width_lower (g : Hardware) (h : Geometry m i N u data) :
    2 ≤ (selectedRig g K h).axes.len := by
  rw [Axis.length_eq]
  simp only [Global.Term,Axes,Fintype.card_fin,Fintype.card_sum]
  have := h.room
  unfold Numeric.Entry.Code.width
  omega

private theorem linked_control {n : ℕ}
    (r : Rig (Term m i) (Fin i) K n) (p : Finder.Plate.Process (Term m i) (Fin i) K)
    (g : MM.Kernels) (t : Marked.Handler (Term m i) (Fin i) K) :
    CellAudit.Linked r p (strip (Marked.control g t (r.side p))) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem dispatch_uniform (g : Hardware) (v : g.Valid) (h : Geometry m i N u data)
    (s : Tied.Source K) (x : Controls b N m i data.M) :
    Uniform (resize x.slots_ok (g.raw K h x)) (g.dispatch v h s x) := by
  let r := resize x.slots_ok (g.raw K h x)
  let p := g.root v m i N x.useTies s x.width
  let t : Marked.Handler (Term m i) (Fin i) K :=
    Summit.handler g.kernels (both m i) data.M x.maxDepth h.size.pos
  exact rack_uniform (linked_control r p g.kernels t) data

theorem device_uniform (g : Hardware) (v : g.Valid) (h : Geometry m i N u data)
    (s : Tied.Source K) :
    Uniform (selectedRig g K h) (g.device v h s) := by
  intro L j k
  apply FixedRack.prefix _ (g.dispatch v h s)
  exact dispatch_uniform g v h s _ L j k

theorem device (g : Hardware) (v : g.Valid) (h : Geometry m i N u data)
    (s : Tied.Source K) :
    ValidRack (selectedRig g K h) (g.device v h s) :=
  (device_uniform g v h s).bounded

theorem device_length (g : Hardware) (v : g.Valid) (h : Geometry m i N u data)
    (s : Tied.Source K) :
    let r := selectedRig g K h
    FixedRack r (r.axes.len+1) (g.device v h s) :=
  (device_uniform g v h s).length (width_lower g h)

end
end FastLDMI.FiniteCargo
