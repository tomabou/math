import FastLDMI.ReductionAudit.Twist

/-! # The only scalar weight test at decoding is a sign test -/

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

theorem undo (h : ∀ i, Fits L (J.w i)) (u : Triple E X Y) :
    OK L (Compile.undo v) (J,u) := by
  unfold Compile.undo
  apply OK.fit
  apply OK.pair
  · apply OK.symm
    · exact OK.silent rfl
    · exact OK.seq (OK.silent rfl) (positives h)
  · exact OK.silent rfl

theorem answer (h : ∀ i, Fits L (J.w i)) (u : Option (Finset (LDMI.Reduction.Arena E X Y F))) :
    OK L (Compile.answer v) (J,u) := by
  unfold Compile.answer
  apply OK.fit
  unfold Prog.mapOpt
  apply OK.congr
  apply OK.fit
  unfold Prog.splitOpt
  apply OK.congr
  apply OK.casesOpt (OK.silent rfl) (OK.silent rfl)
  intro t
  unfold Prog.yes
  apply OK.act
  · exact OK.seq (OK.silent rfl) (undo h _)
  · trivial

end FastLDMI.ReductionAudit
