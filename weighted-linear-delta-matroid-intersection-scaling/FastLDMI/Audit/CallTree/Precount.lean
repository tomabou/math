import FastLDMI.Audit.CallTree.Decision

/-! # Retaining one scalar across a destructive search -/

namespace FastLDMI.CallTree
open Numeric Numeric.Dispatch Numeric.Machine
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 1800
set_option maxRecDepth 3000

variable {I K X A : Type} {t m : ℕ} {E : Engine t m I K X}
  {x y u v : Node t m X} {a b : Clock}
  {i j : Log E} {z : Zone} {P : Mask m}


open Steps (Evaluation runProg)
variable (E)

/-- Load the old live mask once and save the computed count in a local
before control enters any routine that may replace the page. -/
def beforeSearch (x : Node t m X) : Evaluation ℕ :=
  let a := count E x
  ⟨a.value,[.load] ++ a.events⟩

/-- The old page is absent from the inputs of the backward test. -/
def afterSearch (w : Window) (old : ℕ) (y : Node t m X) : Evaluation Choice :=
  let now := count E y
  let test := stay E w now.value
  let common := [.load] ++ now.events ++ writes 6 ++ test.events ++ [.tag,.branch]
  if test.value then
    let retry := runProg Engine.retryCode (w.zone.high,old,now.value)
    ⟨if retry.value then .retry else .choose,
      common ++ [.load] ++ writes 4 ++ retry.events ++ [.tag,.branch]⟩
  else ⟨.cut,common⟩

theorem precount (w : Window) (x y : Node t m X) :
    let a := beforeSearch E x
    let b := afterSearch E w a.value y
    decideNext E w x y = ⟨b.value,a.events ++ b.events⟩ := by
  simp only [decideNext,beforeSearch,afterSearch,List.append_assoc]
  split <;> rfl

theorem after_out (w : Window) (x y : Node t m X) :
    (afterSearch E w (beforeSearch E x).value y).value = (E.next w x y).out := by
  rw [←decideNext_eq,precount]
  rfl

theorem interleave (w : Window) (x y : Node t m X) (l : Log E) :
    tally (operations E (beforeSearch E x) ++ l ++
      operations E (afterSearch E w (beforeSearch E x).value y)) =
      tally l + Clock.value (E.next w x y) := by
  rw [←decideNext_eq,precount]
  rw [tally_append,tally_append,tally_operations,tally_operations]
  apply clock_eq <;>
    simp only [Clock.add_basic,Clock.add_physical,Clock.value,Evaluation.numberValue,
      List.length_append] <;> omega

end FastLDMI.CallTree
