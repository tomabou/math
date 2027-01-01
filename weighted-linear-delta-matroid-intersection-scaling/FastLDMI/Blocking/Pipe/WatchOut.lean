import FastLDMI.Blocking.Pipe.WatchIn

/-! The permission invariant continues across every internal transition, including forecast repainting when the last pending split closes. -/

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

variable {tk : Chit I X K} {cgs cgs₁ cgs₂ : List (Cargo I (Chit I X K))}
    {ep : Pulse I (Mail X I K)} {get : Chit I X K → Cursor I X K}
    {b b' : FullReceiver X Y I K} {a a' : FullArrival X Y I K}
    {qs : List (Packet I X K)} {rs : List (FullArrival X Y I K)}
    {da db : Spool.Bill I}

variable {z : Cargo I (Chit I X K)}

theorem keeps_exit : SchemeAt T H A (onExit parent m skip) := by
  unfold onExit
  split <;> trivial

theorem keeps_choice : SchemeAt T H A (chooseB c parent m a₁ a₂) := by
  unfold chooseB
  split
  · exact keeps_exit
  split
  · split <;> trivial
  trivial

theorem keeps_flat : SchemeAt T H A (flatB L c parent m a₁ a₂) := by
  unfold flatB
  split <;> trivial

theorem keeps_bottom : SchemeAt T H A (bottomB L c parent m) := by
  unfold bottomB
  split
  · unfold orientB
    split <;> trivial
  split
  · trivial
  dsimp only
  unfold orientB
  split <;> trivial

theorem keeps_branch : SchemeAt T H A (branchB B T c parent m k) := by
  unfold branchB
  split <;> trivial

theorem keeps_pop : SchemeAt T H A (unwound parent m skip e hook) := by
  cases hook with
  | stop => exact keeps_exit
  | resume | tie => trivial

theorem keeps_after (g : Scheme T H φ A) :
    SchemeAt T H A (afterB B T c φ m U trail) := by
  cases trail with
  | stop => exact g.merge cluster_full
  | first | second => trivial

theorem Watch.give (h : Watch (L \ S) H A F₀ src)
    (e : followB mode A S L c src = .give ep dst) :
    Watch (L \ S) H A F₀ dst := by
  obtain ⟨_,φ,g,t⟩ := h
  refine ⟨?_,φ,g,Clear.given g t e⟩
  cases src with
  | idle | read | swallow => rw [followB] at e;contradiction
  | start => rw [followB] at e;cases e;exact keeps_choice
  | branch => rw [followB] at e;cases e;exact keeps_branch
  | bottom => rw [followB] at e;cases e;exact keeps_bottom
  | flat => rw [followB] at e;cases e;exact keeps_flat
  | walk => rw [followB,descent] at e;split at e <;> cases e <;> trivial
  | pop => rw [followB] at e;cases e;exact keeps_pop
  | confirm => rw [followB] at e;cases e;trivial
  | back ψ _ _ _ =>
    rw [followB] at e
    cases e
    rw [show ψ = φ from t.1]
    exact keeps_after g

theorem Watch.peer (h : Watch T H A F₀ (.bottom parent m))
    (w : parent.face = .inner sl e) : sl.j ∈ F₀ ∩ T := by
  obtain ⟨_,φ,_,r⟩ := h
  have q := under.face r
  rw [w] at q
  exact Armed.peer q

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
