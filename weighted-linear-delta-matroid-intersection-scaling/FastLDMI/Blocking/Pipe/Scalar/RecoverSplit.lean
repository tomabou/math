import FastLDMI.Blocking.Pipe.Scalar.AgainLaw

/-! Every winning left subtree ends the replay immediately. A failed left subtree supplies the two masks needed by the right call. -/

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
theorem SplitLaw.early (h : SplitLaw A (L \ S) c ψ sides parent q₀ k loan left q₁ data s₁')
    (w : Recovers mode A S L c sink ψ s₁' (parent.first left k loan) q₁ t₁ notice)
    (r : notice.reply = .win plan) (u : tree = .fork k t₁ t₂) :
    Recovers mode A S L c sink ψ sides parent q₀ tree
      (sealAt (L \ S) ψ c parent sides tree (wonNotice A S L ψ k notice plan)) := by
  obtain ⟨d,v,m,f,b,sz,t,p⟩ := w
  rw [r] at t p m
  subst tree
  have j := fork_stitch h.toOpens p
  rw [h.known] at j
  refine recover (duel:=.early parent.face.left (parent.face.right c) data d)
    (sz:=.fork k::sz) ⟨v,m⟩ rfl ?_ ?_ ?_ (j.stop _)
  · rw [DuelLog.eval,h.loaded,h.first,f]
    simp only [ForkData.lift,answerOf,r,h.atPivot]
    rfl
  · rw [h.child];exact b
  · exact t.early (mem_insert_self ..) (subset_union_left.trans (subset_insert ..))

theorem SplitLaw.again (h : SplitLaw A (L \ S) c ψ sides parent q₀ k loan left q₁ data s₁')
    (a : Recovers mode A S L c sink ψ s₁' (parent.first left k loan) q₁ t₁ notice₁)
    (r : notice₁.reply = .loss W)
    (b : Recovers mode A S L c sink ψ s₂'
      (parent.second A (L \ S) c k loan t₁.visited) notice₁.next t₂ notice₂)
    (u : tree = .fork k t₁ t₂)
    (v : AgainLaw L loan k notice₁ notice₂ notice data sides W s₂') :
    Recovers mode A S L c sink ψ sides parent q₀ tree
      (sealAt (L \ S) ψ c parent sides tree notice) := by
  obtain ⟨d,v₁,m₁,f₁,b₁,xs,i,p⟩ := a
  obtain ⟨n,v₂,m₂,f₂,b₂,ys,j,w⟩ := b
  rw [r] at i p m₁
  subst tree
  have f := p.next (dst:=.start (parent.second A (L \ S) c k loan t₁.visited) (trim notice₁.next))
    (fun _ => rfl)
  have l := w.next (dst:=.confirm parent (trim notice.next)
      (Lane.Tree.fork k t₁ t₂).visited) (by
    intro e
    rw [v.restore e]
    rfl)
  have g := fork_stitch h.toOpens (f.chain l)
  rw [h.known] at g
  refine recover (duel:=.again parent.face.left (parent.face.right c) data d n)
    (sz:=.fork k::(xs++ys)) ⟨v₁,m₁,v₂⟩ (m₂.trans v.same.symm) ?_ ?_ ?_ ?_
  · have g₁ : answerOf notice₁ = (notice₁.next.book,.loss W) := by rw [answerOf,r]
    simp only [DuelLog.eval,h.loaded,h.first,f₁,g₁,v.second,f₂,v.unwound]
  · rw [h.child,v.child];exact b₁.chain b₂
  · rw [v.same]
    exact i.both j (mem_insert_self ..) (subset_union_left.trans (subset_insert ..))
      (subset_union_right.trans (subset_insert ..))
  · rw [v.same,v.log];exact g

end Scalar
end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
