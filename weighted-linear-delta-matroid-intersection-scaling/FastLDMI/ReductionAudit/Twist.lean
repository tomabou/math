import FastLDMI.ReductionAudit.Masks
import LDMI.InputCode

/-! # Each sign comparison used to form the input masks -/

namespace FastLDMI.ReductionAudit
open LDMI
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 450000

variable {K A B C D I : Type} {o : Ops K ℚ} {L : ℕ}
variable [Field K] [DecidableEq K] {m : Scale K ℚ}
variable {a b c i j k : ℕ} {x : A} {f : A → B} {g : B → C}
open LDMI.Prog
variable {E X Y F : Type} [DecidableEq E] [LinearOrder X] [LinearOrder Y] [DecidableEq F]
    [Fintype E] [Fintype X] [Fintype Y] [Fintype F]
    {J : Input E X Y K ℚ} {v : Grid m E X Y F}
set_option maxRecDepth 4400
set_option maxHeartbeats 950000

omit [LinearOrder X] [LinearOrder Y] [DecidableEq F] [Fintype X] [Fintype Y] [Fintype F] in
theorem positives (h : ∀ i, Fits L (J.w i)) : OK L (Compile.positiveMask v) J := by
  unfold Compile.positiveMask
  apply OK.fit
  apply OK.collect
  intro i
  apply OK.less
  · exact OK.nil _ _
  · exact OK.silent rfl
  · exact Fits.zero
  · exact h i

theorem leftTwist (h : ∀ i, Fits L (J.w i)) : OK L (Compile.leftTwist v) J := by
  unfold Compile.leftTwist
  exact OK.fit (OK.symm (OK.silent rfl) (positives h))

theorem rightTwist (h : ∀ i, Fits L (J.w i)) : OK L (Compile.rightTwist v) J := by
  unfold Compile.rightTwist
  exact OK.fit (OK.symm (OK.silent rfl) (positives h))

theorem extraMask (h : ∀ i, Fits L (J.w i)) : OK L (Compile.extraMask v) J := by
  unfold Compile.extraMask
  apply OK.congr
  apply OK.fit
  apply OK.ite
  · apply OK.neg
    apply OK.eqN
    · exact OK.parity (OK.card (leftTwist h))
    · exact OK.parity (OK.card (rightTwist h))
  · exact OK.silent rfl
  · exact OK.silent rfl

theorem compulsory (h : ∀ i, Fits L (J.w i)) : OK L (Compile.compulsory v) J := by
  unfold Compile.compulsory
  apply OK.congr
  apply OK.fit
  exact OK.disj (OK.disj
    (OK.disj (OK.disj (OK.silent rfl) (leftTwist h)) (OK.disj (OK.silent rfl) (rightTwist h)))
    (OK.disj (OK.silent rfl) (extraMask h))) (OK.silent rfl)

end FastLDMI.ReductionAudit
