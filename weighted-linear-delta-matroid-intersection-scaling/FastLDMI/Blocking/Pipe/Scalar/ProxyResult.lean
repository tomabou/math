import FastLDMI.Blocking.Pipe.Scalar.Recovers

/-! A proxy bypass emits the decision before any lower calls. The discarded preorder suffix is consumed only after a complete loss. -/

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
theorem retire_stitch (tree : Lane.Tree I)
    (h : Stitch mode A S L c src (onExit parent m true) [] o₀ o₁ hit st) :
    ∃ sz, Screened tree sz hit tree.visited ∧
      Stitch mode A S L c src (.confirm parent m tree.visited) sz o₀ o₁ hit st := by
  cases hit with
  | true => exact ⟨[],Screened.skipped _,h.stop _⟩
  | false =>
    have g := ink_swallow (A:=A) (S:=S) (L:=L) (c:=c) (mode:=mode)
      (parent:=parent) (m:=m) tree ∅ 0 o₁
    rw [union_empty] at g
    have k := h.chain g
    rw [List.nil_append,List.append_nil] at k
    exact ⟨_,Screened.all tree (Subset.refl _),k⟩

theorem retire_relay {u v : X}
    (h : Relay c L (logged sink) q₀ u v q₁ ans R tree)
    (g : chooseB c parent (trim q₀) parent.face.left (parent.face.right c) =
      relayB c parent (trim q₀) u v)
    (p : opening c (trim q₀) parent.face.left (parent.face.right c) =
      .proxy u v (c.replace q₀ u) (c.replace q₀ v)) :
    Recovers mode A S L c sink ψ sides parent q₀ tr
      (sealAt (L \ S) ψ c parent sides tr
        (Notice.out q₁ (parent.face.right c) ans R tree)) := by
  obtain ⟨d,a,w,f,r,j⟩ := relay_log (A:=A) (S:=S) h parent mode
  have z := Stitch.emit (src:=.start parent (trim q₀)) (ep:=pause)
    (by rw [followB,g]) j
  simp only [giveOut,p,List.singleton_append] at z
  obtain ⟨sz,y,l⟩ := retire_stitch tr z
  let b := parent.face.right c
  have e : wins (Notice.out q₁ b ans R tree).reply = ans.isSome := by cases ans <;> rfl
  refine recover (duel:=.proxy parent.face.left b u v (c.replace q₀ u) (c.replace q₀ v) d)
    (sz:=sz) a (w.trans e.symm) ?_ r ?_ ?_
  · rw [DuelLog.eval,f];rfl
  · rw [e];exact y
  · rw [e];exact l

theorem bypass_log (p : Bypass c L (logged sink) q₀ parent.face.left
    (parent.face.right c) q₁ ans R tree) :
    Recovers mode A S L c sink ψ sides parent q₀ tr
      (sealAt (L \ S) ψ c parent sides tr
        (Notice.out q₁ (parent.face.right c) ans R tree)) := by
  have k : (trim q₀).book.key = q₀.book.key := rfl
  cases p with
  | same h =>
    have z := Stitch.emit (mode:=mode) (A:=A) (S:=S) (L:=L) (c:=c)
      (src:=.start parent (trim q₀)) (ep:=pause) (via:=onExit parent (trim q₀) true)
      (by rw [followB,choose_same h]) (Stitch.stay (o₀:=q₀.child.log))
    simp only [giveOut,opening,k,if_pos h,List.append_nil] at z
    obtain ⟨sz,y,l⟩ := retire_stitch tr z
    exact recover (duel:=.same parent.face.left (parent.face.right c)) trivial rfl rfl .empty y l
  | right e g =>
    have h : c.proxy q₀ (parent.face.right c) ≠ none := by cases g;assumption
    apply retire_relay g <;> simp only [chooseB,opening,k,trim_proxy,if_neg e,if_neg h,trim_replace]
  | left e r g =>
    have h : c.proxy q₀ parent.face.left ≠ none := by cases g;assumption
    apply retire_relay g <;>
      simp only [chooseB,opening,k,trim_proxy,if_neg e,if_neg h,r,if_true,trim_replace]

end Scalar
end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
