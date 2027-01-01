import FastLDMI.ReductionAudit.Frame
import LDMI.Compile

/-! # Sign tests in the construction of both matrix blocks -/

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

variable {u v : ℕ} {R : Grid m E (Fin u) (Fin v) F}
  {H : Input E (Fin u) (Fin v) K ℚ}

theorem matrix (h : ∀ i, Fits L (H.w i)) : OK L (Compile.matrix R) H := by
  unfold Compile.matrix
  apply OK.fit
  apply OK.seq _ (OK.silent rfl)
  apply OK.pair _ (OK.silent rfl)
  apply OK.seq _ (OK.silent rfl)
  apply OK.pair _ (OK.silent rfl)
  apply OK.seq _ (OK.silent rfl)
  apply OK.pair
  · exact OK.seq (OK.pair (OK.silent rfl) (leftTwist h)) (OK.silent rfl)
  · exact OK.seq (OK.pair (OK.silent rfl) (rightTwist h)) (OK.silent rfl)

theorem transform (h : ∀ i, Fits L (H.w i)) : OK L (Compile.transform R) H := by
  unfold Compile.transform
  apply OK.fit
  unfold mkProblem
  apply OK.pack
  exact OK.pair (frame h) (OK.pair (matrix h) (endpoints h))

end FastLDMI.ReductionAudit
