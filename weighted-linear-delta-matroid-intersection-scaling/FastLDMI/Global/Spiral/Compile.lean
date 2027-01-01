import FastLDMI.Global.Spiral.Recursion

/-! # Specializing the upper procedures to the computed scalars -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Spiral
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N M D B n x y r u t A j b : ℕ}
    {p : Bank (rows i) i K} {v : Vouchers} {k : Prices}
    {ε a c : ℝ} {q : Arithmetic ε} {f : ScaleFees}
    {data : Label m i}

open Finder Cache.SizePlan

variable {z : Blueprint ε} {w : Bounds z} {s : Tied.Source K} {active : Bool}


namespace Controls
variable (x : Controls B N m i M)

def useTies := x.val.1
def width := x.val.2.1
def maxDepth := x.val.2.2.1
def levels := x.val.2.2.2.1
def localDepth := x.val.2.2.2.2.1
def fan := x.val.2.2.2.2.2.1
def slots := x.val.2.2.2.2.2.2.1
def scale := x.val.2.2.2.2.2.2.2.1
def base := x.val.2.2.2.2.2.2.2.2

theorem base_ok : x.base = x.scale*M := by
  unfold base scale
  rw [x.property]
  rfl

theorem slots_ok : (Depot.entries (both m i) x.fan).length = x.slots := by
  unfold fan slots
  rw [x.property]
  rfl

end Controls

/-- Set up the cache using the scalars that have just been read.
The rate and band sets are ghost data for the potential and invariants.
Actual allocation and enumeration of tags are charged by `plan`. -/
def Blueprint.raw (z : Blueprint ε) (K : Type) [Field K] [DecidableEq K]
    (h : Geometry m i N u data) (x : Controls B N m i data.M) :
    Cache.Rig (Term m i) (Fin i) K (Depot.entries (both m i) x.fan).length where
  terms := ordinal _
  src := inl (Global.terminal h.vertex_pos i)
  axes := both m i
  ω := Depot.axis (both m i) x.fan
  mm := z.q.kernels
  β := Cache.SizePlan.fuel z.q N
  γ := x.fan
  R := 2*x.scale
  M := data.M
  N := N
  a := x.scale
  b := x.levels
  baseSize := x.base
  correctSize := x.base_ok
  bands := Cache.SizePlan.bands x.levels
  plan := do
    let d ← Depot.make (both m i) x.fan
    let v ← Cache.SizePlan.tags x.levels
    Pulse.join d v
  solver := fun _ => Falcon.solve x.localDepth
  seed := z.q.kernels.thin

def resize {T I : Type} (e : n = b) (r : Cache.Rig T I K n) : Cache.Rig T I K b := e ▸ r

def Blueprint.dispatch (z : Blueprint ε) (h : Geometry m i N u data) (s : Tied.Source K)
    (x : Controls B N m i data.M) : Rack (Term m i) (Fin i) K :=
  let r := resize x.slots_ok (z.raw K h x)
  let p := z.root m i N x.useTies s x.width
  let t : Marked.Handler (Term m i) (Fin i) K :=
    Summit.handler z.q.kernels (both m i) data.M x.maxDepth h.size.pos
  Marked.high (Marked.control z.q.kernels t (r.side p)) data

theorem ready_eq (z : Blueprint ε) (h : Geometry m i N u data) (s : Tied.Source K) (B : ℕ) :
    z.dispatch h s (B:=B) ⟨shape B N m i data.M,rfl⟩ =
      z.rack h (decide (B<N)) s (Platter.pad (decide (B<N)) N*N) := rfl

end
end FastLDMI.Global.Spiral
