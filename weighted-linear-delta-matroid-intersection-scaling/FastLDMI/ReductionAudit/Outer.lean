import FastLDMI.ReductionAudit.Matrix
import FastLDMI.ReductionAudit.Return
import FastLDMI.Reduction

/-! # All scalar operations in the outermost reduction -/

namespace FastLDMI.ReductionAudit
open LDMI
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 450000

variable {K A B C D I : Type} {o : Ops K ℚ} {L : ℕ}
variable [Field K] [DecidableEq K] {m : Scale K ℚ}
variable {a b c i j k : ℕ} {x : A} {f : A → B} {g : B → C}
open LDMI.Prog

open Reduction
variable {n x y : ℕ}
set_option maxRecDepth 4200
set_option maxHeartbeats 1250000

theorem copied {J : IntegerInput n x y K} (d : maxWeight J ≤ L) :
    ∀ i, Fits L ((Skew.augment (asRat J)).w i) :=
  fun i => Fits.of_int ((weight_le J i).trans d)

theorem outer {J : IntegerInput n x y K} (d : maxWeight J ≤ L) :
    Safe L (front K n x y) (asRat J) ∧
      ∀ s, Safe L (back K n x y) (Skew.augment (asRat J),s) := by
  have h := copied d
  constructor
  · unfold front
    apply Safe.seq
    · exact OK.silent rfl
    · exact Safe.pair (primitive trivial) (transform h)
  · intro s
    unfold back
    exact Safe.seq (answer h s) (OK.silent rfl)

end FastLDMI.ReductionAudit
