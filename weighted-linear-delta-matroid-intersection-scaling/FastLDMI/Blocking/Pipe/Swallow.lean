import FastLDMI.Blocking.Pipe.FlatProjection

/-! A loss on a relay consumes a complete subtree without traversing its comparisons. This parser only counts unfinished branches and records their pivot indices. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {φ ψ : I → I}

variable {J : Finset I} {o : Arms.Dag.Order I}

variable {X : Type} {a₁ a₂ a₃ a₄ : X}
namespace Memo

variable {b₀ b₁ b₂ : Memo X I K}

variable {ord : I → X} {plan : Plan I K} {ans : Option (Plan I K)}

variable [LinearOrder X] {d : Arms.Dag.Order X} {e : X} {Z : Finset X}
    {tag : Option X}

variable {Y : Type} {okay : Y → Prop} {step : Deck.Child X Y I K}
    {y₀ y₁ : Y} {μ ν : List X} {c₀ c₁ c₂ : ℕ}

variable {c : Machine I X} {s₀ s₁ s₂ s₃ : Tape X I K Y}
    {q₀ q₁ : Reply I K} {tr : Lane.Tree I}

variable {p₀ p₁ p₂ : Notice X I K Y}

variable [DecidableEq K] {j₀ j₁ j₂ : Job I X K} {t₀ t₁ t₂ : Lane.Tree I}
variable {q : Argument I X K}

variable {j : Packet I X K} {z₀ z₁ : X → X}
    {sl : Lane I K} {tree : Lane.Tree I}

open Spool
namespace Conveyor
omit [Fintype I]

variable {sz sz₁ sz₂ : List (Chit I X K)} {hit : Bool}

variable {m m₁ m₂ : ActiveTape X I K} {q₀ q₁ q₂ q₃ : FullTape X Y I K}
    {a₀ a₁' a₂' : FullNotice X Y I K} {sink : Sink X Y I K}
    {J₀ J₁ J₂ : Journal X Y I K} {n : ℕ}

variable {parent : TaskB I X K} {scene : Face I X K} {trail : TrailB I X K}
    {hook : Hook I X K} {mode skip : Bool} {loan : Option (X × X)}
    {src dst via : Cursor I X K} {gas : Spool.Bill I}
    {letters : List (Mail X I K)} {drv : DriveB I X K}

variable {o₀ o₁ o₂ : List (Mail X I K)} {n₀ n₁ n₂ f₀ f₁ f₂ : ℕ}

variable {listed : Finset X} {δ : Deck I X} {b₃ : Memo X I K}
    {letter : Mail X I K}

theorem flat_project (p : FlatRun c L (logged sink) q₀ a₁ a₂ q₁ ans R tree)
    (parent : TaskB I X K) (mode : Bool) :
    Pass (followB mode A S L c) mode c
      (orientB c parent (trim q₀) a₁ a₂) (.confirm parent (trim q₁) ∅)
      [] q₀.child.log q₁.child.log ans.isSome R (3*tree.splits+5) (flatFee c q₀ a₁ a₂) := by
  have e : (trim q₀).book.val = q₀.book.val := rfl
  unfold orientB flatFee
  rw [e]
  unfold FlatRun at p
  split <;> rename_i h
  · rw [if_pos h] at p;exact prepare_project p _ _
  rw [if_neg h] at p;exact prepare_project p _ _

def swallowed (q : TaskB I X K) (s : ActiveTape X I K) (n : ℕ) (V : Finset I) :=
  eat q s n V .leaf

theorem swallow_tree (t : Lane.Tree I) (V : Finset I) (n : ℕ) (o₀ : List (Mail X I K)) :
    Pass (followB mode A S L c) mode c
      (.swallow parent m n V) (swallowed parent m n (t.visited ∪ V))
      (word X K t) o₀ o₀ false ∅ (word X K t).length 0 := by
  induction t generalizing n V with
  | leaf =>
    rw [Lane.Tree.visited,empty_union]
    exact Pass.peek (p:=eat parent m n V) rfl Pass.stay
  | fork k t v ih jh =>
    have l := ih (insert k V) (n+1)
    have r := jh (t.visited ∪ insert k V) n
    have p := l.cont r
    rw [union_empty,Nat.add_zero,←List.length_append] at p
    have e : (Lane.Tree.fork k t v).visited ∪ V = v.visited ∪ (t.visited ∪ insert k V) := by
      ext i
      simp only [Lane.Tree.visited,mem_insert,mem_union]
      tauto
    rw [e,word,List.cons_append,List.length_cons,Nat.add_comm _ 1]
    exact Pass.peek (p:=eat parent m n V) rfl p

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
