import FastLDMI.Audit.CallTree.Contents
import FastLDMI.Audit.CallTree.Concrete

/-! # Determinism of the actual selected raw program after proof erasure -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 44000

variable {K : Type} [Field K] [DecidableEq K] {D n x y m i : ℕ} {ε : ℝ}


/-- Select the very same controller used by the hardware. -/
def Program.selected (P : Program) (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    Bank (rows (labels n x y)) (labels n x y) K :=
  let i := labels n x y
  let s := (prepareDims P.degree n x y).out
  let h := shape i (prepareDims_chosen P.positive n x y)
  let e := P.equipment K (rows i) i (size i) s.2.1 _ h
  P.controller h s e

theorem Program.pages_selected (P : Program) :
    P.pages K n x y = Raw.package n x y
      (shape _ (prepareDims_chosen P.positive n x y)).vertex_pos (P.selected K n x y) :=
  rfl

def Program.installs (P : Program) (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    CallTree.Handler (P.pages K n x y).storage (P.pages K n x y).engine :=
  CallTree.installed (shape _ (prepareDims_chosen P.positive n x y)).vertex_pos
    (P.selected K n x y)

def Program.Stable (P : Program) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (n x y : ℕ), CallTree.StableBank (P.selected K n x y)

theorem Program.Stable.safe {P : Program} (r : P.Stable) :
    (P.installs K n x y).Safe :=
  CallTree.installed_safe (r K n x y) _

theorem Arithmetic.stable (q : Arithmetic ε) (d : 0 < D)
    {z : Kit} {f : ScaleFees} (h : z.Valid f) :
    (q.program d z).Stable := by
  intro K _ _ n x y
  obtain ⟨v,k,r⟩ := q.readyAt (K:=K) d h (labels n x y) (prepareDims_chosen d n x y) rfl
  exact CallTree.covered_bank r

namespace Concrete

theorem clean_stable {p : Bank m i K} (u : CallTree.StableBank p) :
    CallTree.StableBank (clean p) := by
  intro b r q
  have e := u b r q
  cases q <;> exact e

theorem selected_eq (P : Program) :
    (cleared P).selected K n x y = clean (P.selected K n x y) := by
  unfold Program.selected
  dsimp only
  have e (m i N u : ℕ) (data : Label m i) (h : Geometry m i N u data) :
      (cleared P).equipment K m i N u data h = reduced (P.equipment K m i N u data h) := rfl
  simp only [e,controller_eq]
  rfl

theorem cleared_stable {P : Program} (r : P.Stable) : (cleared P).Stable := by
  intro K _ _ n x y
  rw [selected_eq]
  exact clean_stable (r K n x y)

theorem hardware_stable (x : Hardware) (v : x.Valid) : (x.program v).Stable := by
  obtain ⟨s,rfl⟩ := v
  rw [program_eq]
  exact cleared_stable (s.plan.q.stable s.positive
    (Spiral.kit_valid s.bounds s.positive s.sufficient))

open Blocking.Tree.BandInput.Swift (Reader)

theorem compiled_stable {ω : Reader} {p : TS2.Plant.Code} {v : p.Valid}
    (a : Settings ω p v) : (compiled a).Stable :=
  hardware_stable _ a.property

end Concrete

end
end FastLDMI.Global
