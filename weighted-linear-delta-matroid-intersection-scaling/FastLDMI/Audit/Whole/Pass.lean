import FastLDMI.Audit.Whole.Integral
import FastLDMI.Global.Concrete.Expose

/-! # The complete pair-level computation with a single operation log -/

open LDMI
namespace FastLDMI.Whole
open Envelope Reduction Reduction.Physical
noncomputable section
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 100000

variable {K : Type} [Field K] [DecidableEq K] {n x y W : ℕ}


open Padding.Edit

abbrev FrontOutput (n x y : ℕ) (K : Type) :=
  Frame (Vtx n x y) × Signed.Slots (X n x y K) (labels n x y)

/-- Exposes only the data returned by a valid preparation run. In
particular no choice of an integer table is left to the caller. -/
theorem prep_slots {p : Parity n x y K} (h : Valid p W)
    {a : Execution (FrontOutput n x y K)} (r : (shape K n x y).prepare.code.Exec (1,p) a) :
    let b := payload a.value.2
    a.value.2 = Signed.rational b ∧ b.1 = matrix p ∧ b.2.1 = dim n x y ∧
      ValidInput b.1 b.2.2 (1 + dim n x y * W) := by
  obtain ⟨c,e,v⟩ := guaranteed h
  let z : Scaling.Arg (X n x y K) (labels n x y) := (matrix p,dim n x y,c)
  have same : a.value.2 = Signed.rational z := by
    rw [(LDMI.Code.limits r).1]
    dsimp only
    rw [dimension_one,Shape.prices_one]
    exact Prod.ext rfl (Prod.ext rfl (funext e))
  dsimp only
  rw [payload_valid same]
  exact ⟨same,rfl,rfl,v⟩

/-- The reserve multiplication, digit program and extraction are all
executed by the same script interpreter. -/
def reservedScript (v : Backend n x y K) :
    Scaling.Script (calls v)
      (reserved (n:=n) (x:=x) (y:=y) (v.storage.entries v.height) v.engine v.multiplier v.small) :=
  .seq (.localOp (reserve v.multiplier v.small)) (Scaling.Driver.optimizer (calls v))

/-- The saved frame from preparation and the mask returned by the digit
driver are the actual operands of the finishing code. -/
def pass (v : Backend n x y K) : Route (calls v) (Parity n x y K) (Selection n x y) :=
  let w := shape K n x y
  withOne (splice w.prepare.code w.finish.code (feed (script (reservedScript v))))

theorem pass_single (v : Backend n x y K) (h : (calls v).Deterministic) :
    Single (pass v) := by
    unfold pass
    refine one_single ?_
    refine splice_single _ _ ?_
    refine feed_single ?_
    exact script_single (reservedScript v) h

end
end FastLDMI.Whole
