import FastLDMI.Blocking.Pipe.ReducedLane

/-! A full proof of a comparison transfers to the diagonal table with exactly the same tree and consumed palette classes. -/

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

variable {notice notice₀ notice₁ notice₂ : FullNotice X Y I K}

variable {right left : Face I X K}

variable {F₀ F₁ : Finset I}

variable {l l₀ l₁ l₂ : Lane I K}

theorem Echo.seats (h : Echo H l l₁) : l.Seats = l₁.Seats := by
  simp [Lane.Seats,h.left,h.right]

theorem echo_search (g : Scheme T H φ A) (u : Lane.Valid T H φ l)
    (p : Lane.Search o T H φ A l tree U) (h : Echo H l l₁) :
    Lane.Search o T H φ (block H A) l₁ tree U := by
  induction p generalizing l₁ with
  | done t =>
    rw [h.seats]
    exact .done ((h.test g u).symm.trans t)
  | fork t a b ih jh =>
    have f := test_some t
    have m := f.last.1
    rw [h.seats]
    exact .fork ((h.test g u).symm.trans t)
      (ih (u.open g f) (h.first g u m))
      (jh (a.valid_second g u f) (h.second g u m))

theorem echo_ask (g : Scheme T H φ A)
    (p : Lane.Ask o T H φ A x y tree U) :
    Lane.Ask o T H φ (block H A) x y tree U := by
  cases p with
  | done t => exact .done t
  | fork t a b =>
    have m := (test_some t).last.1
    exact .fork t (echo_search g (Lane.Valid.start g m) a (.self _ _))
      (echo_search g (a.follow g m) b (.self _ _))

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
