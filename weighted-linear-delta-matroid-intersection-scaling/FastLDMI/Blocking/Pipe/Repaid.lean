import FastLDMI.Blocking.Pipe.SecondTurn

/-! Connecting a temporary tag when unwinding a two-child comparison accounts for precisely the saved loan, even if the borrowed name represented a masked copy. -/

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

theorem Resumed.tie (h : Resumed none k notice₁ notice₂ notice)
    (a b : X) : Resumed (some (a,b)) k notice₁ notice₂ (notice.connect a b) := by
  refine ⟨h.same,?_,?_,h.paid,h.visits⟩
  · intro e
    have d := h.same.trans e
    cases v : notice.reply with
    | win => rw [v] at d;contradiction
    | loss W =>
      simp only [Notice.connect,Notice.confirm,v,trim_attach,h.restore e]
      rfl
  simp only [Notice.connect,Notice.confirm]
  cases notice.reply <;> exact h.log

theorem resumed_job :
    Resumed (loanB A (trim q₀) j₀.lane j₀.name k) k notice₁ notice₂
      (j₀.returnName A q₀ k (j₀.cont A L k W notice₁ notice₂)) := by
  have h : Resumed none k notice₁ notice₂ (j₀.cont A L k W notice₁ notice₂) := by
    refine ⟨?_,fun _ => rfl,rfl,Subset.refl _,rfl⟩
    unfold Job.cont
    cases notice₂.reply <;> rfl
  unfold Job.returnName loanB
  split
  · exact h
  exact h.tie _ _

theorem resumed_root :
    Resumed (some (e,q.lender k)) k notice₁ notice₂
      ((q.cont L k W notice₁ notice₂).connect e (q.lender k)) := by
  have h : Resumed none k notice₁ notice₂ (q.cont L k W notice₁ notice₂) := by
    refine ⟨?_,fun _ => rfl,rfl,Subset.refl _,rfl⟩
    unfold Argument.cont
    cases notice₂.reply <;> rfl
  exact h.tie _ _

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
