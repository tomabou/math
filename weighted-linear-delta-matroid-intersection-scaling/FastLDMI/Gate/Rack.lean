import FastLDMI.Gate.Root

/-! # The restricted search and the original cache -/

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

def rack (z : Blueprint ε) (h : Geometry m i N u data)
    (active : Bool) (s : Tied.Source K) (width : ℕ) : Rack (Term m i) (Fin i) K :=
  let r := rig z.q K h
  let p := root z m i N active s width
  let t := Summit.positive z.q.kernels K m i N u data h
  Marked.high (Marked.control z.q.kernels t (r.side p)) data

theorem serve (w : Bounds z) (a : 2 ≤ A) (h : Geometry m i N u data)
    (o : active = true → s.Legal N (Plate.cutoff N) (pitch N) j)
    (t : w.point active N*Platter.discount N j ≤ A*(w.point true N+1)) :
    ∃ e, e ≤ (enlarged (table z.q (Bands w)) A).observe N*N*data.M ∧
      Rack.Serves (rack z h active s (Platter.pad active N*N)) (Fin m) data N
        (largeLimit N) ((table z.q (Bands w)).energy N) e := by
  obtain ⟨k,b,p⟩ := funded w h o
  obtain ⟨j',c,l⟩ := w.pivot_ok K m i N u data h
  have l₀ := Cache.Rig.valid (solvent z.q K h) (Summit.local_positive z.q K h) rfl p le_rfl
  have one : 1 ≤ A := by omega
  have e : annual z.q N + w.point active N*Platter.discount N j ≤ Spiral.locate (Bands w) A N := by
    unfold Spiral.locate ceiling
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ one) t
  have v := (Nat.add_le_add (le_refl (annual z.q N*N*data.M)) b).trans
    (show _ ≤ Spiral.locate (Bands w) A N*N*data.M by
      rw [← Nat.add_mul,← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ e))
  have d := Marked.funded z.q h (f:=w.pivot) (r:=Spiral.locate (Bands w) A) c v l l₀
  exact ⟨_,high_cost z.q (Bands w) one N data.M,
    d.serves z.q.valid h.size (Marked.rebuild z.q w.pivot (Spiral.locate (Bands w) A))⟩

end
end FastLDMI.Gate
