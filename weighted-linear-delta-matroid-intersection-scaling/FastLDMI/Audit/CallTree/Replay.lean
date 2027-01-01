import FastLDMI.Audit.CallTree.Projection

/-! # Continuity of the physical command interface -/

namespace FastLDMI.CallTree
open Numeric Numeric.Dispatch Numeric.Machine
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 1800
set_option maxRecDepth 3000

variable {I K X A : Type} {t m : ℕ} {E : Engine t m I K X}
  {x y u v : Node t m X} {a b : Clock}
  {i j : Log E} {z : Zone} {P : Mask m}


/-- The tree carried by an outgoing command. At a raise the inert
proof view recovers the new tree from the same displacement used to
form the endpoint increments. The algorithm already has both outputs
from a single paid execution of `move`. -/
def changed (x : Node t m X) : Request (Fin t) (Fin m) → HeapTree t m
  | .align b => b
  | .raise _ _ d _ => (move x d).value.1
  | _ => x.tree

def Command.target (c : Command E) : Node t m X :=
  ⟨changed c.source c.request,c.result⟩

/-- Consecutive operations must match on both the tree and the store.
The log therefore cannot combine a result with a subsequent command
issued on some other version of the store. -/
inductive Replay (E : Engine t m I K X) :
    Node t m X → List (Command E) → Node t m X → Prop where
  | empty (x) : Replay E x [] x
  | step (c : Command E) {l y} (tail : Replay E c.target l y) :
      Replay E c.source (c::l) y

def actual {q : Request (Fin t) (Fin m)} {s : X} {n : ℕ}
    (r : E.call x q s n) : Command E := ⟨x,q,s,n,r⟩

theorem Replay.single (c : Command E) : Replay E c.source [c] c.target :=
  .step c (.empty _)

theorem Replay.append {l r : List (Command E)}
    (p : Replay E x l v) (q : Replay E v r y) : Replay E x (l ++ r) y := by
  induction p with
  | empty => exact q
  | step c _ ih => exact .step c (ih q)

theorem Align.replay (h : Align E x y i) : Replay E x (commands i) y := by
  cases h with
  | go p =>
    simp only [alignPre,cmd_append,cmd_instructions,cmd_operations,cmd_issue,List.nil_append]
    exact Replay.single (actual p)

variable {ind : Bool} {c : Option ℕ} {d : Fin m → ℕ}

theorem Ask.replay (h : Ask E P ind c x y d i) : Replay E x (commands i) y := by
  cases h with
  | go p =>
    simp only [askPre,cmd_append,cmd_instructions,cmd_operations,cmd_issue,List.nil_append]
    exact Replay.single (actual p)

theorem Up.replay (h : Up E P ind d x y i) : Replay E x (commands i) y := by
  cases h with
  | go p =>
    simp only [upPre,cmd_append,cmd_instructions,cmd_operations,cmd_issue,List.nil_append]
    exact Replay.single (actual p)

theorem Trial.replay (h : Trial E z P x y d i) : Replay E x (commands i) y := by
  cases h with
  | unit =>
    simp only [initialCheck,cmd_append,cmd_instructions,cmd_operations,List.nil_append]
    exact .empty _
  | small _ _ p =>
    simp only [lowCheck,cmd_append,cmd_instructions,List.nil_append]
    exact p.replay
  | medium _ _ a p =>
    simp only [lowCheck,cmd_append,cmd_instructions,cmd_issue,List.nil_append]
    exact .step (actual a) p.replay

theorem Common.replay (h : Common E z P x y i) : Replay E x (commands i) y := by
  cases h with
  | go p q r =>
    rw [cmd_append,cmd_append]
    exact (p.replay.append q.replay).append r.replay

theorem Individual.replay (h : Individual E P x y i) : Replay E x (commands i) y := by
  cases h with
  | go p q a r =>
    rw [cmd_append,cmd_append,cmd_append,cmd_issue,List.append_assoc]
    exact (p.replay.append q.replay).append (.step (actual a) r.replay)

end FastLDMI.CallTree
