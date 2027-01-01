import FastLDMI.Blocking.Pipe.Scalar.LeafResult

/-! A clean disclosure is read in the same order at a root question and at an internal fork. -/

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
theorem flat_arg_log (h : Clean c q₀ q.a q.b) (w : q.tree = .leaf)
    (v : FlatRun c L (logged sink) q₀ q.a q.b q₁ ans R tree) :
    Recovers mode A S L c sink ψ (∅,∅) ⟨φ,Face.arg q,trail⟩ q₀ q.tree
      (q.seal S L ψ (Notice.out q₁ q.b ans R tree)) := by
  let u : TaskB I X K := ⟨φ,Face.arg q,trail⟩
  obtain ⟨d,a,g,f,r,k⟩ := flat_log (A:=A) (S:=S) v u mode
  have b : wins (Notice.out q₁ q.b ans R tree).reply = ans.isSome := by cases ans <;> rfl
  change Recovers mode A S L c sink ψ (∅,∅) u q₀ q.tree
    (sealAt (L \ S) ψ c u (∅,∅) q.tree (Notice.out q₁ q.b ans R tree))
  rw [w]
  refine recover (duel:=.flat q.a q.b none d) (sz:=[.leaf]) a (g.trans b.symm) ?_ r
    Screened.leaf ?_
  · change d.eval L c.ord (insertFresh q₀.book none) = _ at f
    rw [DuelLog.eval,f];rfl
  rw [b]
  exact leaf_stitch (parent:=u) h k

theorem fork_stitch (h : Opens A (L \ S) c parent q₀ k loan left q₁)
    (w : Stitch mode A S L c (.start (parent.first left k loan) (trim q₁)) dst
      sz q₁.child.log o₁ hit st) :
    Stitch mode A S L c (.start parent (trim q₀)) dst
      (.fork k::sz) q₀.child.log o₁ hit
      (.beginAt parent.face.left (parent.face.right c) .clear ::
        .split (splitOut parent.φ A (trim q₀) k parent.face) :: st) := by
  rw [h.log] at w
  have b := Stitch.emit (src:=.branch parent (trim q₀) k)
    (ep:=spend mode (weight A k parent.face)) (by rw [followB,h.state]) w
  have g := Stitch.input (src:=.read parent (trim q₀))
    (tk:=.fork k) (get:=dig parent (trim q₀)) rfl b
  exact clean_input h.clean g

end Scalar
end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
