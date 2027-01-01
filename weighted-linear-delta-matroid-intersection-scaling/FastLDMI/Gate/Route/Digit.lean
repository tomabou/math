import FastLDMI.Gate.Route.Item

/-! # The widening follows the same branches, stages and prices -/

namespace FastLDMI.Gate.Route
open Numeric Numeric.Dispatch Numeric.Machine CallTree
set_option synthInstance.maxSize 2700
set_option maxRecDepth 3800
set_option maxHeartbeats 270000
set_option linter.unusedSectionVars false

variable {I K X A : Type} {t m : ℕ} {E : Engine t m I K X}
    {F : Operation (Fin t) (Fin m) X}
    {x y : Node t m X} {i : Log E} {z : Zone} {P : Mask m}
    {ind : Bool} {c : Option ℕ} {d : Fin m → ℕ}
    {r : Numeric.Dispatch.Route m} {w : Window} {j : Choice}

namespace Widen
variable (h : Widen E F)

theorem trial (a : Trial E z P x y d i) : Trial (swap E F) z P x y d (i.map h.item) := by
  cases a with
  | unit x p =>
    simp only [initialCheck,List.map_append,h.instructions_map,h.operations_map]
    exact .unit x p
  | small p q b =>
    simp only [lowCheck,List.map_append,h.instructions_map]
    exact .small p q (h.ask b)
  | medium p q v b =>
    simp only [lowCheck,List.map_append,h.instructions_map,h.issue_map]
    exact .medium p q (h.run v) (h.ask b)

theorem common (a : CallTree.Common E z P x y i) : CallTree.Common (swap E F) z P x y (i.map h.item) := by
  cases a with
  | go p q b =>
    rw [List.map_append,List.map_append]
    exact .go (h.trial p) (h.up q) (h.align b)

theorem individual (a : Individual E P x y i) : Individual (swap E F) P x y (i.map h.item) := by
  cases a with
  | go p q b c =>
    simp only [List.map_append,h.issue_map]
    exact .go (h.ask p) (h.up q) (h.run b) (h.align c)

theorem search (a : Search E z x y i) : Search (swap E F) z x y (i.map h.item) := by
  cases a with
  | go p q =>
    simp only [searchPre,List.map_append,h.instructions_map,h.issue_map]
    exact .go (h.run p) (h.align q)

theorem pick (a : Pick E z x y r i) : Pick (swap E F) z x y r (i.map h.item) := by
  cases a with
  | special p q =>
    simp only [choiceLog,List.map_append,h.instructions_map,h.operations_map,h.issue_map]
    exact .special (h.run p) q
  | common p q b =>
    simp only [choiceLog,List.map_append,h.instructions_map,h.operations_map,h.issue_map]
    exact .common (h.run p) q (h.common b)

theorem decide (a : After E z x j y r i) : After (swap E F) z x j y r (i.map h.item) := by
  cases a with
  | cut => rw [pairTransfer,h.instructions_map]; exact .cut
  | retry => rw [pairTransfer,h.instructions_map]; exact .retry
  | choose p => exact .choose (h.pick p)

theorem stage (a : Stage E w x y r i) : Stage (swap E F) w x y r (i.map h.item) := by
  cases a with
  | go p q =>
    simp only [List.map_append,h.operations_map]
    exact .go (h.search p) (h.decide q)

theorem loop (a : Loop E w x y r i) : Loop (swap E F) w x y r (i.map h.item) := by
  induction a with
  | stop p q =>
    rw [List.map_append,routeTest,h.instructions_map]
    exact .stop (h.stage p) q
  | next p _ ih =>
    rw [List.map_append,List.map_append,routeTest,h.instructions_map]
    exact .next (h.stage p) ih

theorem opening (a : Opening E x y i) : Opening (swap E F) x y (i.map h.item) := by
  cases a with
  | plain p q =>
    simp only [List.map_append,h.operations_map,h.issue_map]
    exact Opening.plain (E:=swap E F) p (h.run q)
  | marked p q b =>
    simp only [List.map_append,h.operations_map,h.issue_map]
    exact Opening.marked (E:=swap E F) p (h.run q) (h.run b)

theorem finish (a : Finish E r x y i) : Finish (swap E F) r x y (i.map h.item) := by
  cases a with
  | cut p =>
    rw [List.map_append,routeTest,h.instructions_map,h.issue_map]
    exact .cut (h.run p)
  | special p q =>
    rw [List.map_append,List.map_append,routeTest,h.instructions_map,h.issue_map]
    exact .special (h.run p) (h.individual q)

theorem epoch (a : Epoch E x y i) : Epoch (swap E F) x y (i.map h.item) := by
  cases a with
  | go p q b =>
    rw [List.map_append,List.map_append]
    exact .go (h.opening p) (h.loop q) (h.finish b)

theorem rounds (a : Rounds E x y i) : Rounds (swap E F) x y (i.map h.item) := by
  induction a with
  | done x p =>
    simp only [checks,List.map_append,h.instructions_map,h.operations_map]
    exact .done x p
  | more b p _ ih =>
    simp only [checks,List.map_append,h.instructions_map,h.operations_map]
    exact .more b (h.epoch p) ih

theorem digit (a : Digit E x y i) : Digit (swap E F) x y (i.map h.item) := by
  cases a with
  | go p q =>
    rw [List.map_append]
    exact .go (h.align p) (h.rounds q)

end Widen

end FastLDMI.Gate.Route
