import FastLDMI.Global.Concrete.Root

/-! # Equivalence of physical and analyzed marked controllers -/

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
open Spiral Cache.Rig
variable {x : Hardware} {s : Tied.Source K}

theorem strip_eq (r : Cache.Rig (Term m i) (Fin i) K n)
    (p : Plate.Process (Term m i) (Fin i) K)
    (g : MM.Kernels) (t : Marked.Handler (Term m i) (Fin i) K) :
    strip (Marked.control g t ((bare r).side p)) =
      strip (Marked.control g t (r.side p)) := by
  simp only [strip,Marked.control,Cache.Rig.side]
  delta Cache.Rig.install Cache.Rig.next Cache.Rig.update Cache.Rig.locate
  simp only [Cache.Rig.adjust,Cache.Rig.large,Cache.Rig.prepare,Cache.Rig.present,
    Cache.Rig.execute,bare_eq,start_eq,revise_eq,replace_eq,readout_eq]
  rfl

def Hardware.dispatch (z : Hardware) (v : z.Valid) (h : Geometry m i N u data) (s : Tied.Source K)
    (x : Controls B N m i data.M) : Rack (Term m i) (Fin i) K :=
  let r := resize x.slots_ok (z.raw K h x)
  let p := z.root v m i N x.useTies s x.width
  let t : Marked.Handler (Term m i) (Fin i) K :=
    Summit.handler z.kernels (both m i) data.M x.maxDepth h.size.pos
  clear (Marked.high (strip (Marked.control z.kernels t (r.side p))) data)

theorem dispatch_eq (p : Spiral.System) (h : Geometry m i N u data) (s : Tied.Source K)
    (r : Controls B N m i data.M) :
    (hardware p).dispatch ⟨p,rfl⟩ h s r = clear (p.plan.dispatch h s r) := by
  unfold Hardware.dispatch Blueprint.dispatch
  dsimp only
  rw [raw_eq,resize_eq,root_eq,strip_eq,high_eq]
  rfl

def Hardware.device (x : Hardware) (v : x.Valid) (h : Geometry m i N u data)
    (s : Tied.Source K) : Rack (Term m i) (Fin i) K :=
  staged (stamp x.threshold N m i data.M) (x.dispatch v h s)

theorem device_eq (p : Spiral.System) (h : Geometry m i N u data) (s : Tied.Source K) :
    (hardware p).device ⟨p,rfl⟩ h s = clear (p.plan.device p.threshold h s) := by
  have e : (hardware p).dispatch ⟨p,rfl⟩ h s (B:=p.threshold) =
      fun r => clear (p.plan.dispatch h s r) := funext (dispatch_eq p h s)
  unfold Hardware.device
  erw [e]
  rfl

end
end FastLDMI.Global.Concrete
