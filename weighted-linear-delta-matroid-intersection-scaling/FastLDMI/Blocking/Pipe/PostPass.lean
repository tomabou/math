import FastLDMI.Blocking.Pipe.WalkProjection

/-! Postprocessing steps on a loss. A successful prefix requires neither the postprocessing nor any knowledge of its target state. -/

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

theorem Pass.next (h : Pass drv mode c src via sz o₀ o₁ hit R n₀ f₀)
    (e : hit = false → drv via = .give pause dst) :
    Pass drv mode c src dst sz o₀ o₁ hit R (n₀+1) f₀ := by
  cases hit with
  | true => exact (h.full _).relax (Subset.refl _) (Nat.le_succ _) le_rfl
  | false =>
    have k := h.cont (Pass.nop (e rfl) (Pass.stay (R:=∅)))
    simpa only [List.append_nil,union_empty,Nat.add_zero] using k

theorem Pass.force (h : Pass drv mode c src via sz o₀ o₁ hit R n₀ f₀)
    (l : hit = false → via = dst) :
    Pass drv mode c src dst sz o₀ o₁ hit R n₀ f₀ := by
  cases hit with
  | true => exact h.full _
  | false => rw [←l rfl];exact h

theorem submit_project (p : Submit c L (logged sink) q₀ tag a₁ e q₁ ans R tree)
    (parent : TaskB I X K) (skip mode : Bool) (hook : Hook I X K) :
    Pass (followB mode A S L c) mode c
      (launchB parent (trim q₀) skip tag a₁ e hook)
      (.pop parent (trim q₁) skip e hook)
      [] q₀.child.log q₁.child.log ans.isSome R (3*tree.splits+2) 0 := by
  cases p with
  | @run b j p R t g =>
    have h := walk_project (c:=c) (listed:=q₀.listed) (e:=e)
      (S:=S) (A:=A) (μ:=q₀.spare) g parent skip mode (.tie a₁ e hook)
    have l : ((q₀.transfer b j).after a₁ e ans).child.log = j.log := by
      cases ans <;> rfl
    rw [l]
    refine h.next ?_
    intro d
    cases ans with
    | some => contradiction
    | none =>
      simp only [Tape.after,trim_attach]
      rfl

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
