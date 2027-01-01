import FastLDMI.Blocking.Pipe.WarmStart

/-! Hot endpoints of a forecast branch. A reused ordinary root is always one of the delivered labels. An assigned residual vector is immediately available. -/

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

def flatBits (L : Finset I) (c : Machine I X) (cold : X → Option I)
    (m : ActiveTape X I K) (a b : X) : (X → Option I) × List (Option I) :=
  if spot c.row L (c.delta m a b) = none then (cold,[])
  else
    let t := warm cold (m.spare.headD a)
    (t,[t a])

theorem sheltered_flat (v : Vault c T A m cold) (a : Active c T F₀ cold parent)
    (l : Available T F₀ (cold a₁)) :
    Sheltered c T A F₀ G₀ (flatBits L c cold m a₁ a₂).1 (flatBits L c cold m a₁ a₂).2
      (flatB L c parent m a₁ a₂) := by
  unfold flatBits flatB
  split
  · exact ⟨v.tie,a,rfl⟩
  exact ⟨v.load,a.reuse .write,.fresh,v.load.anonymous (l.keep .warm),rfl⟩

def branchBits (A : I → I → K) (cold : X → Option I)
    (m : ActiveTape X I K) (k : I) : Face I X K → X → Option I
  | .root j => warm cold (m.spare.headD j.a)
  | .inner l a =>
    if A l.j k = 0 then cold else warm cold (m.spare.headD a)

theorem right_ready (v : Vault c T A m cold)
    (r : Watch T H A F₀ (.start ⟨φ,.inner sl e,trail⟩ m)) :
    Available T F₀ (cold (c.ord sl.j)) := by
  obtain ⟨_,ψ,_,u⟩ := r
  exact v.ordinal (Armed.peer (under.face u))

theorem sheltered_branch (v : Vault c T A m cold) (a : Active c T F₀ cold parent)
    (r : Watch T H A F₀ (.branch parent m k))
    (y : Watch T H A F₀ (branchB A T c parent m k)) :
    Sheltered c T A F₀ G₀ (branchBits A cold m k parent.face)
      [] (branchB A T c parent m k) := by
  obtain ⟨_,ψ,g,⟨h,_,_⟩,s,f⟩ := r
  have z : Available T F₀ (cold (c.ord (parent.φ k))) := by
    rw [h]
    exact v.ordinal f
  have d := a.1
  unfold branchB at y ⊢
  cases w : parent.face with
  | root j =>
    rw [w] at d y
    refine ⟨v.write,⟨⟨.fresh,?_⟩,d.reuse .write,a.2.reuse .write⟩,rfl⟩
    exact z.keep .warm
  | inner sl e =>
    rw [w] at d y
    simp only [Face.job,Job.first,Job.load,branchBits] at y ⊢
    split
    next p =>
      simp only [if_pos p] at y
      refine ⟨v,⟨⟨?_,right_ready v y⟩,d,a.2⟩,rfl⟩
      simp only [Face.left]
      split
      · exact z
      exact d.2
    next p =>
      simp only [if_neg p] at y
      refine ⟨v.write,⟨⟨.fresh,?_⟩,d.reuse .write,a.2.reuse .write⟩,rfl⟩
      exact right_ready v.write y

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
