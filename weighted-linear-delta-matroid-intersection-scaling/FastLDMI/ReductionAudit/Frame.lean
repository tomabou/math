import FastLDMI.ReductionAudit.Twist
import LDMI.LabelsCode

/-! # All prices used to construct the public frame -/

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

omit [DecidableEq E] [LinearOrder X] [LinearOrder Y] [DecidableEq F]
  [Fintype E] [Fintype X] [Fintype Y] [Fintype F] in
theorem endpoints (h : ∀ i, Fits L (J.w i)) : OK L (Compile.prices v) J := by
  unfold Compile.prices
  apply OK.congr
  apply OK.fit
  apply OK.tab
  intro j
  apply OK.casesOpt (OK.silent rfl) (OK.nil _ _)
  intro i
  apply OK.ite
  · apply OK.less
    · exact OK.nil _ _
    · exact OK.silent rfl
    · exact Fits.zero
    · exact h i
  · exact OK.silent rfl
  · apply OK.opp (OK.silent rfl)
    exact h i

theorem frame (h : ∀ i, Fits L (J.w i)) : OK L (Compile.frame v) J := by
  unfold Compile.frame
  apply OK.fit
  unfold mkFrame
  apply OK.pack
  exact OK.pair (OK.silent rfl) (OK.pair (OK.silent rfl) (OK.pair (compulsory h) (OK.silent rfl)))

end FastLDMI.ReductionAudit
