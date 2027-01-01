import FastLDMI.Blocking.Pipe.PassStep

/-! In the descent subroutine, projecting away a failure mask does not alter scans, selected proxies, or any output coordinates. -/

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

def partTape (b : Memo X I K) (j : Journal X Y I K) (Z : Finset X) (μ : List X) :
    ActiveTape X I K :=
  ⟨strip b,Z,j.serial,μ⟩

def layout (c : Machine I X) (Z : Finset X) (e : X) : Deck I X :=
  ⟨c.row,c.slot,c.H,c.base,c.ord,Z,e⟩

theorem pass_leaf {q₀' : Reply I K} (v : (layout c listed e).scan b₀ x = none)
    (h : logged sink J₀ tag e (erase c.H x) (b₀.val e) J₁ q₀' R) :
    Pass (followB mode A S L c) mode c
      (.walk parent (partTape b₀ J₀ listed μ) skip e tag x hook)
      (.pop parent (partTape (commit b₀ e q₀') J₁ listed μ) skip e hook)
      [] J₀.log J₁.log (planOf q₀').isSome R 1 0 := by
  let s := partTape b₀ J₀ listed μ
  have p : (c.deck s e).scan s.book x = none := v
  have q : J₁.log = J₀.log ++ [signalB s e tag c.H x] := h.1
  have f : partTape (commit b₀ e q₀') J₁ listed μ =
      {s with child := s.child+1} := by
    simp [s,partTape,Journal.serial,q]
  rw [f,q]
  refine Pass.send ?_
  change descent c parent s skip e tag x hook = _
  simp [descent,p]

theorem pass_jump
    (v : (layout c listed e).scan b₀ x = some i)
    (h : Pass (followB mode A S L c) mode c
      (.walk parent (partTape b₀ J₀ listed μ) skip e
        ((layout c listed e).proxy b₀ i) ((layout c listed e).value b₀ i)
        (.resume ((layout c listed e).which b₀ i) tag x hook))
      dst [] J₀.log o₁ hit R n 0) :
    Pass (followB mode A S L c) mode c
      (.walk parent (partTape b₀ J₀ listed μ) skip e tag x hook)
      dst [] J₀.log o₁ hit (insert i R) (1+n) 0 := by
  refine Pass.fetch ?_ h (Deck.scan_some v).1
  let s := partTape b₀ J₀ listed μ
  have p : (c.deck s e).scan s.book x = some i := v
  change descent c parent s skip e tag x hook = _
  simp only [descent,p]
  rfl

theorem trim_resume :
    partTape ((layout c listed e).resume i b₀ b₁) J₀ listed μ =
      tie (partTape b₁ J₀ listed μ) ((layout c listed e).which b₀ i) e := by
  simp [partTape,Deck.resume,tie,Tape.attach,Tape.transfer,layout]

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
