import FastLDMI.ReductionAudit.Splice
import FastLDMI.Audit.Whole.Equivalence

/-! # The two reduction splices on a single integer input -/

namespace FastLDMI.ReductionAudit
open LDMI
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 450000

variable {K A B C D I : Type} {o : Ops K ℚ} {L : ℕ}
open Whole Envelope Reduction Reduction.Physical
noncomputable section
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500

variable [Field K] [DecidableEq K] {n x y : ℕ}
variable {J : IntegerInput n x y K} {v : Backend n x y K}

def paired (L : ℕ) (v : Backend n x y K) :
    Route (calls v) (Parity n x y K) (Selection n x y) :=
  let w := shape K n x y
  withOne (checked L w.prepare.code w.finish.code (feed (script (reservedScript v))))

/-- The initial one and the parity input are produced by a code execution. -/
theorem paired_iff (h : IsSkew J) (g : Selection n x y) (l : Tape (calls v)) :
    paired (ceiling (inputSize n x y) (maxWeight J)) v (problem J) g l ↔
      Whole.pass v (problem J) g l := by
  obtain ⟨_,a,b,_⟩ := stages h
  unfold Whole.pass paired withOne
  dsimp only
  refine exists_congr fun i => and_congr_left fun _ => ?_
  have hs : ((Scaling.DigitSteps.eval (Signed.one _) (problem J)).value.1 : ℚ) = 1 := by
    rw [(Scaling.DigitSteps.eval_spec _ _).1]
    exact Int.cast_one
  rw [hs]
  exact checked_iff a (fun _ => b _) (fun _ _ => Iff.rfl)

/-- Both splices now carry the additional side conditions. No changes
are made to the middle optimization calls or to the event list. -/
def annotatedOuter (v : Backend n x y K) (J : IntegerInput n x y K) :
    LDMI.Result n x y → Tape (calls v) → Prop :=
  let L := ceiling (inputSize n x y) (maxWeight J)
  checked L (front K n x y) (back K n x y) (paired L v) (asRat J)

theorem annotated_iff (h : IsSkew J) (s : LDMI.Result n x y) (l : Tape (calls v)) :
    annotatedOuter v J s l ↔ Whole.outer v J s l := by
  obtain ⟨a,_,_,b⟩ := stages h
  exact checked_iff a b (paired_iff h)

end

end FastLDMI.ReductionAudit
