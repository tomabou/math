import FastLDMI.Audit.Whole.Agreement
import FastLDMI.Audit.Whole.Pass

/-! # Agreement of the complete reduction schedule and the original clock -/

open LDMI
namespace FastLDMI.Whole
open Envelope Reduction Reduction.Physical
noncomputable section
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 180000

variable {K : Type} [Field K] [DecidableEq K] {n x y W : ℕ}


theorem pass_iff (v : Backend n x y K) {p : Parity n x y K} (h : Valid p W)
    (g : Selection n x y) (t : ℕ) :
    observe (pass v) p g t ↔ v.task p g t := by
  unfold pass Backend.task runStorage stage
  rw [one_iff,Signed.withOne_iff]
  refine exists_congr fun s => and_congr_left fun _ => ?_
  apply splice_agree
  intro a e b u
  exact read_exact (reservedScript v) _ (prep_slots h e).1 b u

/-- The outer splice starts at the rational view of the integer input.
Weights are cast and read in place. Both private witnesses are decoded
by the postprocessor supplied with the retained expanded input. -/
def outer (v : Backend n x y K) :
    Route (calls v) (IntegerInput n x y K) (LDMI.Result n x y) :=
  fun J => splice (front K n x y) (back K n x y) (pass v) (asRat J)

theorem outer_single (v : Backend n x y K) (h : (calls v).Deterministic) :
    Single (outer v) := by
  intro J a b i j u r
  exact splice_single (front K n x y) (back K n x y) (core:=pass v) (pass_single v h) u r

theorem outer_iff (v : Backend n x y K) {J : IntegerInput n x y K} (h : IsSkew J)
    (s : LDMI.Result n x y) (t : ℕ) :
    observe (outer v) J s t ↔ Reduction.Exec v.task J s t := by
  change observe (splice (front K n x y) (back K n x y) (pass v)) (asRat J) s t ↔ _
  apply splice_agree
  intro a e b u
  rw [(LDMI.Code.limits e).1]
  exact pass_iff v (valid h) b u

end
end FastLDMI.Whole
