import FastLDMI.Audit.Carry.Digits

/-! # The initial answer reaches the first refinement, and so on -/

namespace FastLDMI.Audit.Carry.Digits
open Scaling Scaling.Driver Scaling.DigitSteps

variable {X S A B : Type} {m : ℕ} {P : Routines X S m} {Q : S → Prop}

theorem raw {f : A → B} (c : Code f) :
    Law Q (.localOp c : Script P c.run) (fun _ => True) (fun _ => True) :=
  Law.localOp c (fun _ _ => trivial)

theorem prep : Law Q (prepScript P) (fun _ => True) (fun _ => True) :=
  ((raw _).seq (Law.loop _ (raw _))).save.seq (raw _)

theorem place : Law Q (placeScript P) (fun _ => True) (fun _ => True) :=
  ((raw _).seq (Law.loop _ (raw _))).save.seq (raw _)

theorem boot (d : Supplies Q P) :
    Law Q (bootScript P) (fun _ => True) (fun u => Q u.2) :=
  ((raw _).seq d.opening).save

theorem advance (d : Supplies Q P) :
    Law Q (advanceScript P) (fun u => Q u.2) (fun u => Q u.2) := by
  have a : Law Q (.localOp (advanceStageCode X S m) : Script P _)
      (fun u => Q u.2) (fun u => Q u.2) := Law.localOp _ (fun _ h => h)
  have b : Law Q (.localOp (nextArgCode X S m) : Script P _)
      (fun u => Q u.2) (fun u => Q u.2) := Law.localOp _ (fun _ h => h)
  exact (a.seq (b.seq d.refine).save).seq (Law.localOp _ (fun _ h => h))

theorem run (d : Supplies Q P) :
    Law Q (program P) (fun _ => True) Q :=
  (((prep.seq place).seq (boot d)).seq (Law.loop _ (advance d))).seq
    (Law.localOp _ (fun _ h => h))

theorem main {p : Routines X (Answer m S) m} {q : Answer m S → Prop}
    (d : Supplies q p) :
    Law q (optimizer p) (fun _ => True) (fun _ => True) :=
  (run d).seq (Law.localOp _ (fun _ _ => trivial))

end FastLDMI.Audit.Carry.Digits
