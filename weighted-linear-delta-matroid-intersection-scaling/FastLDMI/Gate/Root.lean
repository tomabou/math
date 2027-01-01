import FastLDMI.Gate.View.Verified
import FastLDMI.Global.Spiral.Main

/-! # Restrict the root to calls with a finite execution -/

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

/-- Same subroutine and price, with domain restricted as an invariant. -/
def root (z : Blueprint ε) (m i N : ℕ) (active : Bool) (s : Tied.Source K)
    (width : ℕ) : Plate.Process (Term m i) (Fin i) K :=
  restrict (fun x => ready (Platter.Concrete.erase (z.plan m i N active s)) (ordinal _) (ordinal _)
    z.ordinary width x ∧ Gate.View.safe (Platter.Concrete.erase (z.plan m i N active s)) x)
    (z.root m i N active s width)

theorem funded (w : Bounds z) (h : Geometry m i N u data)
    (o : active = true → s.Legal N (Plate.cutoff N) (pitch N) j) :
    ∃ t, t ≤ w.point active N*Platter.discount N j*N*data.M ∧
      Plate.Verified (root z m i N active s (Platter.pad active N*N)) data N (fan N) t := by
  let d := z.plan m i N active s
  have v : Platter.Room d (ordinal _) (ordinal i) data.M :=
    ⟨h.size.cover,h.size.height,data.large,h.room_axis,
      (ordinal_len _).le.trans h.terms,(ordinal_len _).le.trans h.pairs⟩
  have b : Platter.Design d data.M (w.product N) (w.service N) j :=
    ⟨v.budget,data.large,v.space,w.grid_ok N,handles w h o⟩
  exact ⟨_,Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Platter.coeff_le d fan w.product w.service j z.constant)),
    Gate.View.verified z.certified v b (fan N)⟩

end
end FastLDMI.Gate
