import FastLDMI.Blocking.Pipe.Sheltered

/-! A newly entered comparison stores an optional address only when taking the proxy branch. The stack of resume records starts empty. -/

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

variable {z : Cargo I (Chit I X K)}

variable {cold cool thin : X → Option I} {G₀ G₁ : Finset I}
    {key key' : Option I} {pile : List (Option I)}

def chosenBits (c : Machine I X) (cold : X → Option I) (m : ActiveTape X I K)
    (a b : X) : List (Option I) :=
  if m.book.key a = m.book.key b then []
  else if c.proxy m b = none then
    if c.proxy m a = none then [] else [cold (c.replace m b)]
  else [cold (c.replace m a)]

theorem sheltered_exit (v : Vault c T A m cold) (a : Active c T F₀ cold parent) :
    Sheltered c T A F₀ G₀ cold [] (onExit parent m skip) := by
  unfold onExit
  split <;> exact ⟨v,a,rfl⟩

theorem sheltered_relay (v : Vault c T A m cold) (a : Active c T F₀ cold parent)
    (l : Available T F₀ (cold a₁)) (r : Available T F₀ (cold a₂)) :
    Sheltered c T A F₀ G₀ cold [cold (c.replace m a₁)] (relayB c parent m a₁ a₂) := by
  have h := v.replace (G₀:=G₀) (l.more subset_union_left)
  have q := v.replace (G₀:=G₀) (r.more subset_union_left)
  exact ⟨v,a,q.2,h.1,rfl⟩

theorem sheltered_start (v : Vault c T A m cold) (a : Active c T F₀ cold parent) :
    Sheltered c T A F₀ G₀ cold (chosenBits c cold m parent.face.left (parent.face.right c))
      (chooseB c parent m parent.face.left (parent.face.right c)) := by
  unfold chosenBits chooseB
  split
  · exact sheltered_exit v a
  split
  · split
    · exact ⟨v,a,rfl⟩
    exact sheltered_relay v a a.1.2 a.1.1
  exact sheltered_relay v a a.1.1 a.1.2

theorem sheltered_orient (v : Vault c T A m cold) (a : Active c T F₀ cold parent)
    (l : Available T F₀ (cold a₁)) (r : Available T F₀ (cold a₂)) :
    Sheltered c T A F₀ G₀ cold [] (orientB c parent m a₁ a₂) := by
  unfold orientB
  split
  · exact ⟨v,a,rfl,r,l⟩
  exact ⟨v,a,rfl,l,r⟩

def bottomBits (L : Finset I) (cold : X → Option I)
    (c : Machine I X) (q : TaskB I X K) (m : ActiveTape X I K) :=
  match q.face with
  | .root _ => cold
  | .inner l a =>
    if spot c.row L l.screen = none then cold else warm cold (m.spare.headD a)

theorem sheltered_bottom (v : Vault c T A m cold) (a : Active c T F₀ cold parent) :
    Sheltered c T A F₀ G₀ (bottomBits L cold c parent m) [] (bottomB L c parent m) := by
  have d := a.1
  cases w : parent.face with
  | root j =>
    rw [w] at d
    rw [bottomBits,bottomB,w]
    exact sheltered_orient v a d.1 d.2
  | inner sl e =>
    rw [w] at d
    rw [bottomBits,bottomB,w]
    dsimp only
    split
    · exact ⟨v,a,rfl⟩
    exact sheltered_orient v.write (a.reuse .write) .fresh (d.2.keep .warm)

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
