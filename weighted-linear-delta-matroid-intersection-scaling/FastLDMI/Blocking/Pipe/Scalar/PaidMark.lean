import FastLDMI.Blocking.Pipe.Scalar.Inked

/-! Cursor annotations use only the authorized stock at a fork and diagonal probes during unresolved DFS. -/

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
variable {s₁' s₂' : Sides I} {data : ForkData I X K}
abbrev DeskEvent (I X K : Type) :=
  StageEvent I (Shipment I X K) (Mail X I K) (Physical I X K)

def paidStroke (w : Zone I X K) (ps : List (Option I)) :
    Cursor I X K → List (Stroke I X K)
  | .walk _ m _ e _ x _ =>
    [.descend e (pickOut (w.plan.deck m e) m.book (weak w.plan w.matrix x (ps.headD none)))]
  | src => giveOut w.paid w.live w.plan src

def paidMark (w : Zone I X K) : DeskEvent I X K → List (Stroke I X K)
  | .receive s z => takeIn s.1.2 z.1
  | .send s _ => paidStroke (w.granted s.1.1) s.2.2 s.1.2

theorem paidStroke_eq {cold : X → Option I} {ps : List (Option I)} {G : Finset I}
    (u : Provisioned w.plan w.T w.matrix w.stock G cold ps src) :
    paidStroke w ps src = giveOut w.matrix w.live w.plan src := by
  cases src with
  | branch q m k =>
    obtain ⟨_,φ,_,v⟩ := u.access
    obtain ⟨⟨d,t,_⟩,_,_⟩ := v.grow inter_subset_left
    subst φ
    cases q with
    | mk φ f h =>
      cases f with
      | root => rfl
      | inner l a =>
        have b : Armed w.T φ w.stock l := t
        simp [paidStroke,giveOut,splitOut,sideData,Zone.paid,restricted_in b.peer]
  | walk q m sk e t x h =>
    have d := u.memory
    cases ps with
    | nil => exact False.elim d
    | cons a ps =>
      obtain ⟨_,_,_,v,_⟩ := d
      have g := v.scan (m:=m) (e:=e) u.diag
      simp only [paidStroke,giveOut,pickOut,List.headD_cons,g]
  | _ => rfl

theorem marked_desk (w : Zone I X K) :
    Marks (resolve w.H) (enough w) (creditMark w.matrix w.live w.plan) (paidMark w) where
  recv := by rintro _ v ⟨rfl,_⟩ x;rfl
  emit := by
    rintro _ v ⟨rfl,G,u⟩ ep
    exact (paidStroke_eq (w:=w.granted v.1.1) u).symm

end Scalar
end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
