import FastLDMI.ScalingPrograms

/-!
# The execution relation for integer cost scaling

Each component is assembled from the finite grammar. The time of a callback
is the cost of its execution on this very argument. The static bounds in the
second part are consequences of the code.
-/

namespace FastLDMI.Scaling.Driver

open Code
open Task (Loop save seq)

variable {X S : Type} {m : Nat}

def countLoop := Loop countingCode advanceCountCode.run

def prep (X : Type) (m : Nat) : Task (Arg X m) (Scaled X m) :=
  Task.seq (save (Task.seq (startCountCode X m).run countLoop)) (prepareCode X m).run

def measureLoop (m : Nat) := Loop (measuringCode m) (advanceMeasureCode m).run

def place (X : Type) (m : Nat) : Task (Scaled X m) (Pending X m) :=
  Task.seq (save (Task.seq (startMeasureCode X m).run (measureLoop m))) (initialTableCode X m).run

def boot (P : Routines X S m) : Task (Pending X m) (Stage X S m) :=
  save (Task.seq (argumentCode X m).run P.first)

def advance (P : Routines X S m) : Task (Stage X S m) (Stage X S m) :=
  Task.seq (Task.seq (advanceStageCode X S m).run (save (Task.seq (nextArgCode X S m).run P.next)))
    (forgetCode X S m).run

def digitLoop (P : Routines X S m) := Loop (refiningCode X S m) (advance P)

/-- Size and input weights are actually read. Neither the maximal magnitude
nor the number of digits nor a fuel bound is supplied as input. -/
def solve (P : Routines X S m) : Task (Arg X m) S :=
  Task.seq (Task.seq (Task.seq (Task.seq (prep X m) (place X m)) (boot P)) (digitLoop P))
    (finishCode X S m).run

def prepScript (P : Routines X S m) : Script P (prep X m) :=
  .seq (.save (.seq (.localOp _) (.loop _ (.localOp _)))) (.localOp _)

def placeScript (P : Routines X S m) : Script P (place X m) :=
  .seq (.save (.seq (.localOp _) (.loop _ (.localOp _)))) (.localOp _)

def bootScript (P : Routines X S m) : Script P (boot P) :=
  .save (.seq (.localOp _) .first)

def advanceScript (P : Routines X S m) : Script P (advance P) :=
  .seq (.seq (.localOp _) (.save (.seq (.localOp _) .next))) (.localOp _)

def program (P : Routines X S m) : Script P (solve P) :=
  .seq (.seq (.seq (.seq (prepScript P) (placeScript P)) (bootScript P))
    (.loop _ (advanceScript P))) (.localOp _)

theorem deterministic {P : Routines X S m} (h : P.Deterministic) :
    Task.Deterministic (solve P) := (program P).deterministic h

/- These equalities count the static grammar one instruction at a time. -/

@[simp] theorem startCount_bound : (startCountCode X m).bound = 11 := rfl
@[simp] theorem counting_bound : countingCode.bound = 12 := rfl
@[simp] theorem advanceCount_bound : advanceCountCode.bound = 31 := rfl

@[simp] theorem prepare_bound : (prepareCode X m).bound = 95 + 35 * m := by
  simp only [prepareCode, src, l, r, num, mul, add, fetch, Code.bound]
  omega

@[simp] theorem startMeasure_bound : (startMeasureCode X m).bound = 6 := rfl

@[simp] theorem measuring_bound : (measuringCode m).bound = 6 + 55 * m := by
  simp only [measuringCode, src, l, r, num, sub, less, Code.le, fetch, Code.bound]
  omega

@[simp] theorem advanceMeasure_bound : (advanceMeasureCode m).bound = 15 := rfl

@[simp] theorem initialTable_bound : (initialTableCode X m).bound = 18 + 57 * m := by
  simp only [initialTableCode, src, l, r, num, sign, add, sub, less, fetch, Code.bound, Nat.reduceAdd, show max (33 : Nat) 17 = 33 by rfl]
  omega

@[simp] theorem argument_bound : (argumentCode X m).bound = 18 + 36 * m := by
  simp only [argumentCode, src, l, r, num, mul, sub, fetch, Code.bound]
  omega

@[simp] theorem refining_bound : (refiningCode X S m).bound = 12 := rfl

@[simp] theorem advanceStage_bound : (advanceStageCode X S m).bound = 37 + 114 * m := by
  simp only [advanceStageCode, src, l, r, num, finer, less, add, sub, fetch, Code.bound, Nat.reduceAdd, show max (66 : Nat) 80 = 80 by rfl]
  omega

@[simp] theorem nextArg_bound : (nextArgCode X S m).bound = 23 + 36 * m := by
  simp only [nextArgCode, Code.bound, argument_bound]
  omega

@[simp] theorem forget_bound : (forgetCode X S m).bound = 8 := rfl
@[simp] theorem finish_bound : (finishCode X S m).bound = 1 := rfl

end FastLDMI.Scaling.Driver
