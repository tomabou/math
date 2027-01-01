import FastLDMI.Blocking.Pipe.WalkSignal

/-! A whole DFS is simulated by unsolicited output requests. The winning request ends the row immediately, before unwinding its pending resume frames. -/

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

theorem walk_project
    (p : Deck.Walk (layout c listed e) L (logged sink) b₀ J₀ tag x b₁ J₁ ans R tree)
    (parent : TaskB I X K) (skip mode : Bool) (hook : Hook I X K) :
    Pass (followB mode A S L c) mode c
      (.walk parent (partTape b₀ J₀ listed μ) skip e tag x hook)
      (.pop parent (partTape b₁ J₁ listed μ) skip e hook)
      [] J₀.log J₁.log ans.isSome R (3*tree.splits+1) 0 := by
  induction p generalizing hook with
  | done v h => exact pass_leaf v h
  | @win b v s tag x t i ans R u h g ih =>
    have f := ih (.resume ((layout c listed e).which b i) tag x hook)
    have l := pass_jump h f
    refine (l.full _).relax (Subset.refl _) ?_ le_rfl
    simp only [Lane.Tree.splits];omega
  | @loss b v z s tag x t w i ans R U u y h g k ih jh =>
    have f := ih (.resume ((layout c listed e).which b i) tag x hook)
    have r := jh hook
    rw [trim_resume] at r
    have q : Pass (followB mode A S L c) mode c
        (.pop parent (partTape v t listed μ) skip e
          (.resume ((layout c listed e).which b i) tag x hook))
        (.pop parent (partTape z w listed μ) skip e hook)
        [] t.log w.log ans.isSome U (1+(3*y.splits+1)) 0 :=
      Pass.nop rfl r
    have l := pass_jump h (f.cont q)
    refine l.relax (Subset.refl _) ?_ le_rfl
    simp only [Lane.Tree.splits];omega

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
