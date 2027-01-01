import FastLDMI.Blocking.Pipe.Scalar.Retired

/-! A syntax tree returns the initial book with precisely the charged mask updates, together with the complete reply. The cursor itself still carries only provisional labels. -/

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
def Recovers (mode : Bool) (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (sink : Sink X Y I K) (ψ : I → I) (sides : Sides I)
    (parent : TaskB I X K) (s : FullTape X Y I K) (tree : Lane.Tree I)
    (p : FullNotice X Y I K) :=
  ∃ d : DuelLog I X K, d.valid ∧ d.won = wins p.reply ∧
    d.eval A (L \ S) L c.ord ψ s.book sides = answerOf p ∧
    Ribbon sink s.child p.next.child d.answers ∧
    ∃ sz, Screened tree sz (wins p.reply) tree.visited ∧
      Stitch mode A S L c (.start parent (trim s))
        (.back parent.φ (trim p.next) parent.tail tree.visited)
        sz s.child.log p.next.child.log (wins p.reply) d.strokes

theorem recover (a : duel.valid) (w : duel.won = wins notice.reply)
    (f : duel.eval A (L \ S) L c.ord ψ q₀.book sides =
      Choice.seal (L \ S) ψ parent.face.left (parent.face.right c) sides (answerOf notice))
    (r : Ribbon sink q₀.child notice.next.child duel.answers)
    (v : Screened tree sz (wins notice.reply) tree.visited)
    (l : Stitch mode A S L c (.start parent (trim q₀))
      (.confirm parent (trim notice.next) tree.visited) sz
      q₀.child.log notice.next.child.log (wins notice.reply) duel.strokes) :
    Recovers mode A S L c sink ψ sides parent q₀ tree
      (sealAt (L \ S) ψ c parent sides tree notice) := by
  refine ⟨duel,a,?_,by rw [answer_seal,f],?_⟩
  · cases notice with
    | mk next reply paid visits => cases reply <;> exact w
  cases notice with
  | mk next reply paid visits =>
    cases reply with
    | win plan => exact ⟨r,sz,v,l.stop _⟩
    | loss W =>
      let Z := cluster (L \ S) ψ (sides.1 ∪ W ∪ sides.2)
      refine ⟨r,sz,v,?_⟩
      exact l.next
        (dst:=.back parent.φ
          (trim (next.attach parent.face.left (parent.face.right c) Z)) parent.tail tree.visited)
        (by intro;rw [trim_attach];rfl)

theorem clean_input (h : Clean c q₀ parent.face.left (parent.face.right c))
    (l : Stitch mode A S L c (.read parent (trim q₀)) dst sz q₀.child.log o₁ hit st) :
    Stitch mode A S L c (.start parent (trim q₀)) dst sz q₀.child.log o₁ hit
      (.beginAt parent.face.left (parent.face.right c) .clear :: st) := by
  have a := Stitch.emit (src:=.start parent (trim q₀)) (ep:=pause)
    (by rw [followB,choose_open h]) l
  obtain ⟨e,t,y⟩ := h
  have k : (trim q₀).book.key = q₀.book.key := rfl
  simp only [giveOut,opening,k,if_neg e,trim_proxy,t,y,if_true] at a
  exact a

end Scalar
end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
