import FastLDMI.Blocking.Pipe.Scalar.Stitch

/-! A postlude carrying no new decisions is performed exactly on loss. -/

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

namespace Scalar
variable [Fintype X] {w : Zone I X K}
variable {st st₀ st₁ st₂ : List (Stroke I X K)} {out₀ out₁ out₂ : List (Reply I K)}
    {events : List (StageEvent I (Chit I X K) (Mail X I K) (Cursor I X K))}
    {word₀ word₁ word₂ : List (Mail X I K)}
theorem Stitch.next (h : Stitch mode A S L c src via sz o₀ o₁ hit st)
    (g : hit = false → followB mode A S L c via = .give pause dst)
    (l : giveOut A L c via = [] := by rfl) :
    Stitch mode A S L c src dst sz o₀ o₁ hit st := by
  cases hit
  · have p := Stitch.emit (g rfl) (Stitch.stay (o₀:=o₁))
    simpa [l] using h.chain p
  · exact h.stop _

theorem Stitch.pass (e : followB mode A S L c src = .give pause via)
    (g : Stitch mode A S L c via dst sz o₀ o₁ hit st)
    (l : giveOut A L c src = [] := by rfl) :
    Stitch mode A S L c src dst sz o₀ o₁ hit st := by
  simpa only [l,List.nil_append] using Stitch.emit e g

inductive Ribbon (sink : Sink X Y I K) : Journal X Y I K → Journal X Y I K →
    List (Reply I K) → Prop
  | empty {s} : Ribbon sink s s []
  | more {s tag e x y u q R v rs} : logged sink s tag e x y u q R →
      Ribbon sink u v rs → Ribbon sink s v (q :: rs)

theorem Ribbon.one {r₀ : Reply I K} (h : logged sink J₀ tag e x y J₁ r₀ R) :
    Ribbon sink J₀ J₁ [r₀] := .more h .empty

theorem Ribbon.chain (h : Ribbon sink J₀ J₁ out₀)
    (g : Ribbon sink J₁ J₂ out₁) : Ribbon sink J₀ J₂ (out₀++out₁) := by
  induction h with
  | empty => exact g
  | more h _ ih => exact .more h (ih g)

end Scalar
end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
