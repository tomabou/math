import FastLDMI.Blocking.Pipe.ProjectCompare

/-! Localization of all numerical tests used in provisional search. The first processor is unchanged when every off-diagonal entry of its table is replaced by zero. -/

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

def block (H : Finset I) (A : I → I → K) (j i : I) :=
  if j ∈ H ∧ i ∈ H then A j i else 0

def Agrees (H : Finset I) (x y : I → K) := ∀ i ∈ H, x i = y i

theorem Agrees.refl (H : Finset I) (x : I → K) : Agrees H x x := fun _ _ => rfl

theorem Agrees.block {j : I} (g : Scheme T H φ A) (m : j ∈ T) :
    Agrees H (A j) (block H A j) := by
  intro i h
  by_cases e : j ∈ H
  · simp [Conveyor.block,e,h]
  simp [Conveyor.block,e,g.suffix j m e i h]

theorem Agrees.mask (h : Agrees H x y) (U : Finset I) :
    Agrees H (erase U x) (erase U y) := by
  intro i m
  simp [erase,h i m]

theorem Agrees.later (h : Agrees H x y) (z₀ : Agrees H z w) (m : i ∈ H) :
    Agrees H (later x z i) (later y w i) := by
  intro j n
  simp [Pipe.later,h i m,h j n,z₀ i m,z₀ j n]

theorem Agrees.last (h : Agrees H x y) (r : Agrees H z w) :
    o.last H (Route.offer x) (Route.offer z) = o.last H (Route.offer y) (Route.offer w) := by
  unfold Arms.Dag.Order.last
  congr 1
  ext i
  by_cases m : i ∈ H
  · simp [Arms.Dag.Kernel.mark,Route.offer,m,h i m,r i m]
  simp [Arms.Dag.Kernel.mark,m]

theorem Agrees.probe (h : Agrees H x y) (r : Agrees H z w) :
    probe o H x z = probe o H y w := by
  unfold Pipe.probe
  rw [h.last r]
  cases k : o.last H (Route.offer y) (Route.offer w) with
  | none => rfl
  | some i =>
    have m : i ∈ H := ((o.some H _ _ i).mp k).1
    have d : Agrees H (if z i = 0 then z else Pipe.later z x i)
        (if w i = 0 then w else Pipe.later w y i) := by
      rw [r i m]
      split
      · exact r
      exact r.later h m
    simp only [d.last d]

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
