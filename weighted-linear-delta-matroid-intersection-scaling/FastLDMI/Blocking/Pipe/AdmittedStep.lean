import FastLDMI.Blocking.Pipe.Permitted

/-! The processor cannot introduce a new hard ordinary read by a private step. Every newly usable name arrives on the input stream under its own permission. -/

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

def Allowed (T : Finset I) (φ : I → I) (F : Finset I) : IOState I X K → Prop
  | .need f => ∀ z, Attached T φ F z → Clear T φ F (f z)
  | .give _ r => Clear T φ F r

theorem under.dig (h : under T φ F₀ parent) :
    Allowed T φ F₀ (.need (dig parent m)) := by
  intro z u
  cases z with
  | item => exact False.elim u
  | leaf => exact h
  | fork => exact ⟨h,u⟩

theorem under.swallow (h : under T φ F₀ parent) (v : marked φ F₀ V) :
    Allowed T φ F₀ (.need (eat parent m n V)) := by
  intro z u
  cases z with
  | item => exact False.elim u
  | leaf => cases n <;> exact ⟨h,v⟩
  | fork =>
    refine ⟨h,?_⟩
    unfold marked
    rw [image_insert]
    exact insert_subset u.2 v

theorem Clear.allowed (g : Scheme (L \ S) H φ A)
    (h : Clear (L \ S) φ F₀ src) :
    Allowed (L \ S) φ F₀ (followB mode A S L c src) := by
  cases src with
  | idle =>
    intro z u
    cases z with
    | item => exact False.elim u
    | leaf | fork => trivial
  | start => exact under.choose h
  | read => exact under.dig h
  | branch => exact clear_branch h
  | bottom => exact under.bottom h
  | flat => exact under.flat h
  | walk =>
    rw [followB]
    unfold descent
    dsimp only
    split <;> exact h
  | pop _ _ _ _ h₀ =>
    cases h₀ with
    | stop => exact under.exit h
    | tie | resume => exact h
  | swallow => exact under.swallow h.1 h.2
  | confirm => exact ⟨h.1.1,under.tail h.1,h.2⟩
  | back => exact clear_after g h

theorem Clear.numerical (h : Clear T φ F₀ (.branch parent m k)) :
    φ k ∈ F₀ ∧ ∀ l a, parent.face = .inner l a → l.j ∈ F₀ := by
  refine ⟨h.2.2,?_⟩
  intro l a e
  have w := under.face h.1
  rw [e] at w
  exact Armed.peer w

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
