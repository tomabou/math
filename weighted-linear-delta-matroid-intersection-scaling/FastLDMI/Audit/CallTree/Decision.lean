import FastLDMI.Audit.CallTree.Movement

/-! # Tests after search and the branch that picks a move -/

namespace FastLDMI.CallTree
open Numeric Numeric.Dispatch Numeric.Machine
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 1800
set_option maxRecDepth 3000

variable {I K X A : Type} {t m : ℕ} {E : Engine t m I K X}
  {x y u v : Node t m X} {a b : Clock}
  {i j : Log E} {z : Zone} {P : Mask m}


open Steps (Evaluation number_dispatch runProg)

variable (E)

/-- The counter inputs are loaded from the old and new live masks.
Three pair constructions prepare the zone test. Only a successful
zone test triggers a retry computation and its two argument pairs. -/
def decideNext (w : Window) (x y : Node t m X) : Evaluation Choice :=
  let old := count E x
  let now := count E y
  let test := stay E w now.value
  let common := [.load] ++ old.events ++ [.load] ++ now.events ++
    writes 6 ++ test.events ++ [.tag,.branch]
  if test.value then
    let retry := runProg Engine.retryCode (w.zone.high,old.value,now.value)
    ⟨if retry.value then .retry else .choose,
      common ++ [.load] ++ writes 4 ++ retry.events ++ [.tag,.branch]⟩
  else ⟨.cut,common⟩

theorem decideNext_eq (w : Window) (x y : Node t m X) :
    (decideNext E w x y).numberValue = E.next w x y := by
  simp only [Engine.next,←count_eq,←stay_eq,←Steps.number_dispatch_eq Engine.retryCode,
    decideNext,Evaluation.numberValue]
  split <;> simp only [List.length_append,List.length_cons,List.length_nil,
    writes,List.length_replicate] <;> apply congrArg (Value.mk _) <;> omega

def choiceLog (x : Node t m X) : Log E :=
  instructions E (reads 4 ++ writes 6) ++ operations E (select E x) ++
    instructions E [.tag,.branch]

theorem choiceLog_eq (x : Node t m X) :
    tally (choiceLog E x) = Clock.fields 4 6 1 + Clock.value (E.select x) := by
  simp only [choiceLog,tally_append,tally_instructions,tally_operations,select_eq]
  apply clock_eq <;> simp [reads,writes,Clock.fields,Clock.value]
  omega

def pairTransfer : Log E := instructions E [.load,.store]

theorem pairTransfer_eq : tally (pairTransfer E) = Clock.fields 1 1 0 := rfl

end FastLDMI.CallTree
