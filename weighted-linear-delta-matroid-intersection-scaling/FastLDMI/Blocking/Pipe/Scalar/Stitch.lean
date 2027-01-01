import FastLDMI.Blocking.Pipe.Scalar.Token

/-! Composition of complete and interrupted row segments, retaining their ordered decision stream. -/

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
theorem TraceB.chain (h : TraceB mode A S L c src sz₁ word₀ false via st₀)
    (g : TraceB mode A S L c via sz₂ word₁ hit dst st₁) :
    TraceB mode A S L c src (sz₁++sz₂) (word₀++word₁) hit dst (st₀++st₁) := by
  generalize d : false = lost at h
  induction h with
  | stay => exact g
  | take e h ih => rw [List.cons_append,List.append_assoc];exact .take e (ih g d)
  | send e h ih => rw [List.append_assoc,List.append_assoc];exact .send e (ih g d)
  | hit => contradiction

theorem TraceB.stop (h : TraceB mode A S L c src sz letters true via st)
    (dst : Cursor I X K) : TraceB mode A S L c src sz letters true dst st := by
  generalize d : true = lost at h
  induction h with
  | stay => contradiction
  | take e h ih => exact .take e (ih d)
  | send e h ih => exact .send e (ih d)
  | hit e w => exact .hit e w

def Stitch (mode : Bool) (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (src dst : Cursor I X K) (sz : List (Chit I X K)) (start finish : List (Mail X I K))
    (hit : Bool) (st : List (Stroke I X K)) :=
  ∃ ys, TraceB mode A S L c src sz ys hit dst st ∧ finish = start ++ ys

theorem Stitch.stay :
    Stitch mode A S L c src src [] o₀ o₀ false [] :=
  ⟨[],.stay,(List.append_nil _).symm⟩

theorem Stitch.stop (h : Stitch mode A S L c src via sz o₀ o₁ true st)
    (dst : Cursor I X K) : Stitch mode A S L c src dst sz o₀ o₁ true st := by
  obtain ⟨_,h,e⟩ := h
  exact ⟨_,h.stop dst,e⟩

theorem Stitch.chain (h : Stitch mode A S L c src via sz₁ o₀ o₁ false st₀)
    (g : Stitch mode A S L c via dst sz₂ o₁ o₂ hit st₁) :
    Stitch mode A S L c src dst (sz₁++sz₂) o₀ o₂ hit (st₀++st₁) := by
  obtain ⟨_,h,e⟩ := h
  obtain ⟨_,g,j⟩ := g
  exact ⟨_,h.chain g,by rw [j,e,List.append_assoc]⟩

theorem Stitch.emit (a : followB mode A S L c src = .give ep via)
    (g : Stitch mode A S L c via dst sz o₀ o₁ hit st)
    (m : ep.message = none := by rfl) :
    Stitch mode A S L c src dst sz o₀ o₁ hit (giveOut A L c src ++ st) := by
  obtain ⟨_,g,j⟩ := g
  exact ⟨_,.send a g,by simpa only [m,Option.toList_none,List.nil_append]⟩

theorem Stitch.input (a : followB mode A S L c src = .need get)
    (g : Stitch mode A S L c (get tk) dst sz o₀ o₁ hit st) :
    Stitch mode A S L c src dst (tk::sz) o₀ o₁ hit (takeIn src tk ++ st) := by
  obtain ⟨_,g,j⟩ := g
  exact ⟨_,.take a g,j⟩

end Scalar
end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
