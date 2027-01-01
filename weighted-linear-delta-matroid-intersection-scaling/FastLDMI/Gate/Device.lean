import FastLDMI.Gate.Branch

/-! # Guarded dispatch at the computed dimensions -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Gate
open Global Global.Spiral
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2700
set_option maxRecDepth 4600
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [DecidableEq K] {m i N M D B n x y r u t A j b : ℕ}
    {p : Bank (rows i) i K} {v : Vouchers} {k : Prices}
    {ε a c : ℝ} {q : Arithmetic ε} {f : ScaleFees}
    {data : Global.Label m i}

open Finder Cache.SizePlan

variable {z : Blueprint ε} {w : Bounds z} {s : Tied.Source K} {active : Bool}

def dispatch (z : Blueprint ε) (h : Geometry m i N u data) (s : Tied.Source K)
    (x : Controls B N m i data.M) : Rack (Term m i) (Fin i) K :=
  let r := resize x.slots_ok (z.raw K h x)
  let p := root z m i N x.useTies s x.width
  let t : Marked.Handler (Term m i) (Fin i) K :=
    Summit.handler z.q.kernels (both m i) data.M x.maxDepth h.size.pos
  Marked.high (Marked.control z.q.kernels t (r.side p)) data

theorem first_dispatch (z : Blueprint ε) (h : Geometry m i N u data) (s : Tied.Source K) (B : ℕ) :
    dispatch z h s (B:=B) ⟨shape B N m i data.M,rfl⟩ =
      rack z h (decide (B<N)) s (Platter.pad (decide (B<N)) N*N) := rfl

def device (z : Blueprint ε) (B : ℕ) (h : Geometry m i N u data)
    (s : Tied.Source K) : Rack (Term m i) (Fin i) K :=
  staged (stamp B N m i data.M) (dispatch z h s)

theorem serve_device (w : Bounds z) (d : 0 < D) (l : LargeAbove w D B)
    (r : Prior (fees w B) K N) (h : Geometry m i N u data) :
    ∃ j, j ≤ (fees w B).observe N*N*data.M ∧
      Rack.Serves (device z B h (source z.q d r)) (Fin m) data N
        (largeLimit N) ((fees w B).energy N) j := by
  obtain ⟨j,m,x⟩ := serve_branch w d l r h
  refine ⟨_,m,?_⟩
  unfold device
  apply prepend _ (stamp_time B h) h.pos
  rw [stamp_val,first_dispatch]
  exact x

end
end FastLDMI.Gate
