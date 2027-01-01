import FastLDMI.Global.Spiral.Compile

/-! # Connecting upper, lower, and unit operations on the same input -/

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


def Blueprint.device (z : Blueprint ε) (B : ℕ) (h : Geometry m i N u data)
    (s : Tied.Source K) : Rack (Term m i) (Fin i) K :=
  staged (stamp B N m i data.M) (z.dispatch h s)

theorem device_served (w : Bounds z) (d : 0 < D) (l : LargeAbove w D B)
    (r : Prior (fees w B) K N) (h : Geometry m i N u data) :
    ∃ j, j ≤ (fees w B).observe N*N*data.M ∧
      Rack.Serves (z.device B h (source z.q d r)) (Fin m) data N
        (largeLimit N) ((fees w B).energy N) j := by
  obtain ⟨j,m,x⟩ := branch_cost w d l r h
  refine ⟨_,m,?_⟩
  unfold Blueprint.device
  apply prepend _ (stamp_time B h) h.pos
  rw [stamp_val,ready_eq]
  exact x

def Blueprint.equipment (z : Blueprint ε) (B : ℕ) (h : Geometry m i N u data)
    (s : Tied.Source K) : Equipment m i K :=
  ⟨z.device B h s,Gliding.Convoy.program z.q.kernels K m i N u data h,unitMotion z.q.kernels h⟩

theorem installed (w : Bounds z) (d : 0 < D) (l : LargeAbove w D B)
    (r : Prior (fees w B) K N) (h : Geometry m i N u data) :
    Installed (z.equipment B h (source z.q d r)) (fees w B) data N u := by
  obtain ⟨a,b⟩ := w.move_ok K m i N u data h
  exact ⟨device_served w d l r h,a,b,z.q.preserves h,z.q.unit h⟩

end
end FastLDMI.Global.Spiral
