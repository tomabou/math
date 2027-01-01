import FastLDMI.Blocking.Pipe.Scalar.LineSync

/-! Reading back the true palette and winning plan from the recovered logical replies. -/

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
variable {s₁' s₂' : Sides I} {data : ForkData I X K}
variable {ps ps₀ ps₁ : List (PacketLog I X K)} {issue : PacketLog I X K}
variable {port : Ports X} {service : Sink X (Receiver X I K Y) I K}
    {ac : Arrival X I K Y} {ys : List (Arrival X I K Y)}
    {first last : Journal X (Receiver X I K Y) I K}
    {cap width : ℕ} {lower : Memo.Link X I K}
    {result : Journal X (Receiver X I K lower.Queue) I K}
    {ans₀ : Arrival X I K lower.Queue} {rs' : List (Arrival X I K lower.Queue)}
variable {F : Finset X}
variable {base : Assembly I (Mail X I K)} {s : Sheet base.stack}
    {hs : List (Finset I)} {finish : lower.Queue} {quota : ℕ}
variable {D₀ : Type} {bids : List (Bid D₀ I K)} {stamp : ℕ → X}
    {out : Ending D₀ lower} {bid : Bid D₀ I K}
structure Resolution (D I K : Type) where
  colors : I → I
  selected : Option (Bid D I K × Plan I K)
  remaining : List (Bid D I K)

def reportEnding (v : Ending D₀ lower) : Resolution D₀ I K :=
  ⟨v.colors,v.winner.map (fun h => (h.request,h.plan)),v.unused⟩

def applyReplies (T : Finset I) :
    (I → I) → List (Bid D₀ I K) → List (Reply I K) → Resolution D₀ I K
  | φ,[],_ => ⟨φ,none,[]⟩
  | φ,bs,[] => ⟨φ,none,bs⟩
  | φ,_::bs,.loss W::rs => applyReplies T (over T φ W) bs rs
  | φ,b::bs,.win p::_ => ⟨φ,some (b,p),bs⟩

theorem read_scan (s : Scan o S L stamp lower finish φ bids out) :
    ∃ rs, Ribbon lower.sink finish out.next rs ∧
      applyReplies (L \ S) φ bids (fill ((taken out).map (openBit o L)) rs) =
        reportEnding out := by
  induction s with
  | stop => exact ⟨[],.empty,rfl⟩
  | @success s φ q qs v plan R g =>
    cases g with
    | send h k =>
      refine ⟨_,.one k,?_⟩
      change applyReplies _ _ _ (fill [openBit o L q] _) = _
      simp only [openBit,show decide (spot o L q.y ≠ none) = true from decide_eq_true h]
      rfl
  | @pass u φ q qs v W R d h s ih =>
    obtain ⟨rs,m,e⟩ := ih
    cases h with
    | dark h =>
      refine ⟨_,m,?_⟩
      change applyReplies _ _ _ (fill (openBit o L q :: (taken d).map _) _) = _
      simp only [openBit,h,ne_eq,not_true_eq_false,decide_false,fill,applyReplies]
      exact e
    | send h k =>
      refine ⟨_,.more k m,?_⟩
      change applyReplies _ _ _ (fill (openBit o L q :: (taken d).map _) _) = _
      simp only [openBit,show decide (spot o L q.y ≠ none) = true from decide_eq_true h]
      exact e

end Scalar
end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
