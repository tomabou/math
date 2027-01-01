import FastLDMI.Audit.CallTree.Replay

/-! # A continuous chain of commands throughout the whole digit -/

namespace FastLDMI.CallTree
open Numeric Numeric.Dispatch Numeric.Machine
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 1800
set_option maxRecDepth 3000

variable {I K X A : Type} {t m : ℕ} {E : Engine t m I K X}
  {x y u v : Node t m X} {a b : Clock}
  {i j : Log E} {z : Zone} {P : Mask m}


theorem search_result {r : X} {p : ℕ} (q : E.call x (Engine.searchRequest z) r p) :
    (actual q).target = ⟨x.tree,r⟩ := by
  change Node.mk (changed x (Engine.searchRequest z)) r = _
  unfold Engine.searchRequest
  split <;> rfl

theorem Search.replay (h : Search E z x y i) : Replay E x (commands i) y := by
  cases h with
  | go p r =>
    simp only [searchPre,cmd_append,cmd_instructions,cmd_issue,List.nil_append]
    refine .step (actual p) ?_
    rw [search_result]
    exact r.replay

variable {r : Route m} {k : Choice} {w : Window}

theorem Pick.replay (h : Pick E z x y r i) : Replay E x (commands i) y := by
  cases h with
  | special p _ =>
    simp only [choiceLog,cmd_append,cmd_instructions,cmd_operations,cmd_issue,List.append_nil]
    exact .single (actual p)
  | common p _ b =>
    simp only [choiceLog,cmd_append,cmd_instructions,cmd_operations,cmd_issue,List.append_nil]
    exact .step (actual p) b.replay

theorem After.replay (h : After E z x k y r i) : Replay E x (commands i) y := by
  cases h with
  | cut | retry =>
    rw [pairTransfer,cmd_instructions]
    exact .empty _
  | choose p => exact p.replay

theorem Stage.replay (h : Stage E w x y r i) : Replay E x (commands i) y := by
  cases h with
  | go p q =>
    simp only [cmd_append,cmd_operations,List.nil_append,List.append_nil]
    exact p.replay.append q.replay

theorem Loop.replay (h : Loop E w x y r i) : Replay E x (commands i) y := by
  induction h with
  | stop p _ =>
    rw [cmd_append,routeTest,cmd_instructions,List.append_nil]
    exact p.replay
  | next p _ ih =>
    rw [cmd_append,cmd_append,routeTest,cmd_instructions,List.append_nil]
    exact p.replay.append ih

theorem Opening.replay (h : Opening E x y i) : Replay E x (commands i) y := by
  cases h with
  | plain _ p =>
    rw [cmd_append,cmd_operations,cmd_issue,List.nil_append]
    exact .single (actual p)
  | marked _ p q =>
    rw [cmd_append,cmd_append,cmd_operations,cmd_issue,cmd_issue,List.nil_append]
    exact .step (actual p) (.single (actual q))

theorem Finish.replay (h : Finish E r x y i) : Replay E x (commands i) y := by
  cases h with
  | cut p =>
    rw [cmd_append,cmd_issue,routeTest,cmd_instructions,List.append_nil]
    exact .single (actual p)
  | special p g =>
    rw [cmd_append,cmd_append,cmd_issue,routeTest,cmd_instructions,List.append_nil]
    exact .step (actual p) g.replay

theorem Epoch.replay (h : Epoch E x y i) : Replay E x (commands i) y := by
  cases h with
  | go p q r =>
    rw [cmd_append,cmd_append]
    exact (p.replay.append q.replay).append r.replay

theorem Rounds.replay (h : Rounds E x y i) : Replay E x (commands i) y := by
  induction h with
  | done =>
    simp only [checks,cmd_append,cmd_instructions,cmd_operations,List.nil_append]
    exact .empty _
  | more _ p _ ih =>
    simp only [checks,cmd_append,cmd_instructions,cmd_operations,List.nil_append]
    exact p.replay.append ih

theorem Digit.replay (h : Digit E x y i) : Replay E x (commands i) y := by
  cases h with
  | go p q =>
    rw [cmd_append]
    exact p.replay.append q.replay

end FastLDMI.CallTree
