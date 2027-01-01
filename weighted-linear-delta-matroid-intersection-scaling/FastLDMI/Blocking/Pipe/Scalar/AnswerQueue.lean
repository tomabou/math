import FastLDMI.Blocking.Pipe.Scalar.QueueResult

/-! Lower replies are a chronological queue. The journal of requests fixes every reply by the single-valued service relation. -/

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
theorem Ribbon.suffix (r : Ribbon sink J₀ J₁ out₀) :
    ∃ ms, J₁.log = J₀.log ++ ms := by
  induction r with
  | empty => exact ⟨[],(List.append_nil _).symm⟩
  | more h _ ih =>
    obtain ⟨ms,e⟩ := ih
    rw [e,h.1,List.append_assoc];exact ⟨_,rfl⟩

theorem Ribbon.unique (u : Sink.Unique sink) (h : Ribbon sink J₀ J₁ out₀)
    (g : Ribbon sink J₀ J₁ out₁) : out₀ = out₁ := by
  induction h generalizing out₁ with
  | empty =>
    cases g with
    | empty => rfl
    | more a b =>
      obtain ⟨ms,e⟩ := b.suffix
      rw [a.1,List.append_assoc] at e
      have l := congrArg List.length e
      simp at l
  | @more s t e x y v r R w rs m h ih =>
    cases g with
    | empty =>
      obtain ⟨ms,k⟩ := h.suffix
      rw [m.1,List.append_assoc] at k
      have l := congrArg List.length k
      simp at l
    | @more _ t' e' x' y' v' r' R' _ rs' m' g =>
      obtain ⟨ms,k⟩ := h.suffix
      obtain ⟨ns,l⟩ := g.suffix
      rw [m.1,List.append_assoc] at k
      rw [m'.1,List.append_assoc] at l
      have a := (List.cons.inj (List.append_cancel_left (k.symm.trans l))).1
      cases a
      obtain ⟨b,rfl,_⟩ := u _ _ _ _ _ _ _ _ m.2 m'.2
      have z : v = v' := by
        have d := m.1.trans m'.1.symm
        cases v;cases v'
        simp only at b d
        subst_vars;rfl
      subst v'
      rw [ih g]

def fill : List Bool → List (Reply I K) → List (Reply I K)
  | [],_ => []
  | false::ds,rs => .loss ∅ :: fill ds rs
  | true::ds,r::rs => r :: fill ds rs
  | true::_,[] => []

def liveBit (c : Machine I X) (L : Finset I) (m : Mail X I K) :=
  decide (spot c.row L m.x ≠ none)

end Scalar
end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
