import FastLDMI.Blocking.Pipe.Scalar.DuelParse

/-! The only table lookup performed during a depth-first descent is the exposed proxy query. The emitted leaf is matched to the next lower reply. -/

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
variable {r₀ r₁ r₂ : Reply I K} {path path' : PathLog I X K}
    {flat : FlatLog I X K} {duel duel' : DuelLog I X K}
    {sides : Sides I}
theorem ink_leaf (v : (layout c listed e).scan b₀ x = none)
    (h : logged sink J₀ tag e (erase c.H x) (b₀.val e) J₁ r₀ R) :
    Stitch mode A S L c
      (.walk parent (partTape b₀ J₀ listed μ) skip e tag x hook)
      (.pop parent (partTape (commit b₀ e r₀) J₁ listed μ) skip e hook)
      [] J₀.log J₁.log (planOf r₀).isSome [.descend e none] := by
  let s := partTape b₀ J₀ listed μ
  have p : (c.deck s e).scan s.book x = none := v
  have q : J₁.log = J₀.log ++ [signalB s e tag c.H x] := h.1
  have f : partTape (commit b₀ e r₀) J₁ listed μ =
      {s with child := s.child+1} := by
    simp [s,partTape,Journal.serial,q]
  have z : followB mode A S L c (.walk parent s skip e tag x hook) =
      .give ⟨some (signalB s e tag c.H x),none,false⟩
        (.pop parent {s with child := s.child+1} skip e hook) := by
    change descent c parent s skip e tag x hook = _
    simp only [descent,p]
  have k : giveOut A L c (.walk parent s skip e tag x hook) =
      [.descend e none] := by simp only [giveOut,pickOut,p,Option.map_none]
  rw [f,← k]
  refine ⟨_,?_,q⟩
  cases (planOf r₀).isSome
  · exact .send z .stay
  · exact .hit z rfl

theorem ink_jump (v : (layout c listed e).scan b₀ x = some i)
    (h : Stitch mode A S L c
      (.walk parent (partTape b₀ J₀ listed μ) skip e
        ((layout c listed e).proxy b₀ i) ((layout c listed e).value b₀ i)
        (.resume ((layout c listed e).which b₀ i) tag x hook))
      dst [] J₀.log o₁ hit st) :
    Stitch mode A S L c (.walk parent (partTape b₀ J₀ listed μ) skip e tag x hook)
      dst [] J₀.log o₁ hit (.descend e (some (i,(layout c listed e).which b₀ i)) :: st) := by
  let s := partTape b₀ J₀ listed μ
  have p : (c.deck s e).scan s.book x = some i := v
  have k : giveOut A L c (.walk parent s skip e tag x hook) =
      [.descend e (some (i,(layout c listed e).which b₀ i))] := by
    simp only [giveOut,pickOut,p,Option.map_some];rfl
  change Stitch _ _ _ _ _ _ _ _ _ _ _ ([_] ++ _)
  rw [← k]
  refine Stitch.emit (ep:=⟨none,some (c.base i),false⟩) ?_ h
  change descent c parent s skip e tag x hook = _
  simp only [descent,p]
  rfl

end Scalar
end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
