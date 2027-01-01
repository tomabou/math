import FastLDMI.Audit.MassHigh.Rack
import FastLDMI.Global.Spiral.Main

/-! # Installing the physical handlers at the selected dimensions -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Audit.Mass
open Global Global.Finder Global.Cache.SizePlan Global.Spiral
open Scaling Numeric Numeric.Dispatch Numeric.Dynamic Polar Arbor Tier Tier.Panel
noncomputable section
set_option maxHeartbeats 180000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 2400
variable {K : Type} [Field K] [DecidableEq K] {m i N u : ℕ} {data : Label m i}
    {ε : ℝ} {z : Blueprint ε} {s : Tied.Source K} {active : Bool}

omit [DecidableEq K] in
theorem stage {T I W U : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I]
    {R : ℕ} {d : Data T I} {P : Pulse U} {g : U → Rack T I K}
    (a : High (g P.val) W d N R) : High (staged P g) W d N R where
  watch := by
    rintro A α B D y X G w v e i q c m l j p _ ⟨_,run,_⟩
    exact a.watch v e i q c m l j run
  batch := by
    rintro A α B D y X G w v e i q c m l seen strict p _ ⟨_,run,_⟩
    exact a.batch v e i q c m l seen strict run

theorem dispatched (w : Bounds z) (h : Geometry m i N u data) {j : ℕ}
    (o : active = true → s.Legal N (Plate.cutoff N) (pitch N) j) :
    High (z.rack h active s (Platter.pad active N*N)) (Fin m) data N (largeLimit N) := by
  obtain ⟨k,b,p⟩ := root_charge w h o
  obtain ⟨j',c,l⟩ := w.pivot_ok K m i N u data h
  have l₀ := Cache.Rig.valid (solvent z.q K h) (Summit.local_positive z.q K h) rfl p le_rfl
  let r := annual z.q N*N*data.M + k
  have v : r ≤ r*N*data.M :=
    (Nat.le_mul_of_pos_right _ h.pos).trans (Nat.le_mul_of_pos_right _ data.large)
  exact from_budget (Marked.funded z.q h (f:=w.pivot) (r:=fun _ => r) c v l l₀)

end
end FastLDMI.Audit.Mass
