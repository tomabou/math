import FastLDMI.Blocking.Pipe.Scalar.AnswerQueue

/-! Restoring replies to quiet root questions by merging a stream of presence bits with the parsed packet answers. -/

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

theorem stream_peel {start : Receiver X I K Y} {head : Arrival X I K Y}
    (k : Deck.Unique step) (p : Receive A S L c step start j head)
    (r : head.reply = .loss W) (w : Stream A S L c step start (j::qs) ys ac) :
    ∃ rs z, ys = head::rs ∧ Stream A S L c step head.final qs rs z := by
  cases w with
  | win a g =>
    obtain rfl := a.unique k p
    rw [r] at g
    contradiction
  | more a _ t =>
    obtain rfl := a.unique k p
    exact ⟨_,_,rfl,t⟩

theorem synchronize (g : Deck.Good A S L c.H okay step)
    (k : Deck.Unique step) (d : Services A S L c okay step port service)
    (t : Transcript (logged service) Journal.serial first letters last R hit)
    (u : Receptive A S L c okay first.state)
    (v : Coherent c S L F first.state.tape (readMail port c S L letters))
    (f : Space c (L \ S) n first.state F)
    (z : (labels F (readMail port c S L letters)).card ≤ n)
    (w : Stream A S L c step first.state (readMail port c S L letters) ys ac) :
    Ribbon service first last (fill (letters.map (liveBit c L)) (ys.map Arrival.reply)) := by
  induction t generalizing F ys ac with
  | stop => exact .empty
  | @won b v' tag e x y π R m =>
    let j : Mail X I K := ⟨b.serial,tag,e,x,y⟩
    have q : service b.state j v'.state (.win π) R := m.2
    have h : spot c.row L j.x ≠ none := by
      intro l
      have a := (d.quiet q l).2.1
      contradiction
    rw [readMail_cons,if_neg h] at v w
    obtain ⟨a,p,_,eq,_⟩ := d.delivery g u q h v.first f.room
    have l := (w.unique k (.win p eq)).1
    rw [l,List.map_cons,List.map_nil,List.map_cons,List.map_nil]
    change Ribbon _ _ _ (fill [liveBit c L j] _)
    rw [liveBit,show decide (spot c.row L j.x ≠ none) = true from decide_eq_true h,fill,eq]
    exact .one m
  | @pass b v' endq tag e x y W R ms V hit m _ ih =>
    let j : Mail X I K := ⟨b.serial,tag,e,x,y⟩
    have q : service b.state j v'.state (.loss W) R := m.2
    change Ribbon _ _ _ (fill (List.map (liveBit c L) (j::ms)) _)
    rw [List.map_cons,liveBit]
    rw [readMail_cons] at v z w
    by_cases h : spot c.row L j.x = none
    · rw [if_pos h] at v z w
      obtain ⟨a,v₀,_⟩ := d.quiet q h
      obtain rfl := Reply.loss.inj v₀
      have i := ih (F:=F) (ac:=ac) (ys:=ys)
      rw [a] at i
      simp only [h,ne_eq,not_true_eq_false,decide_false,fill]
      exact .more m (i u v f z w)
    rw [if_neg h] at v z w
    obtain ⟨a,p,l,e',_⟩ := d.delivery g u q h v.first f.room
    have y := p.valid g u v.first f.room
    obtain ⟨r,s⟩ := p.shield g u v.first f.room
    have f' := f.transfer u p y e' ((card_le_card labels_one).trans z)
    rw [← l] at ih
    obtain ⟨rs,_,rfl,t⟩ := stream_peel k p e' w
    rw [show decide (spot c.row L j.x ≠ none) = true from decide_eq_true h,
      List.map_cons,fill,e']
    exact .more m (ih y.state (v.next r s) f' z t)
  | pad _ _ ih => exact ih u v f z w

end Scalar
end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
