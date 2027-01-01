import FastLDMI.Blocking.Pipe.Vacated

/-! Every active endpoint of a probe, including suspended ancestor endpoints, has a full value or an already delivered column. A dictionary write makes a name available unconditionally. -/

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

def Hot (c : Machine I X) (T F : Finset I) (cold : X → Option I) (f : Face I X K) :=
  Available T F (cold f.left) ∧ Available T F (cold (f.right c))

def Shelf (c : Machine I X) (T F : Finset I) (cold : X → Option I) :
    TrailB I X K → Prop
  | .stop => True
  | .first f _ _ h | .second f _ _ _ h => Hot c T F cold f ∧ Shelf c T F cold h

def Active (c : Machine I X) (T F : Finset I) (cold : X → Option I)
    (q : TaskB I X K) := Hot c T F cold q.face ∧ Shelf c T F cold q.tail

def Reuse (F F' : Finset I) (cold cool : X → Option I) :=
  F ⊆ F' ∧ bypassed cold cool

theorem Reuse.refl : Reuse F₀ F₀ cold cold :=
  ⟨Subset.refl _,fun _ _ f => f⟩

theorem Reuse.write : Reuse F₀ F₀ cold (warm cold e) :=
  ⟨Subset.refl _,bypassed.warm⟩

theorem Reuse.update (u : F₀ ⊆ F₁) : Reuse F₀ F₁ cold cold :=
  ⟨u,fun _ _ f => f⟩

theorem Hot.reuse (v : Hot c T F₀ cold scene) (h : Reuse F₀ F₁ cold cool) :
    Hot c T F₁ cool scene :=
  ⟨(v.1.keep h.2).more h.1,(v.2.keep h.2).more h.1⟩

theorem Shelf.reuse (v : Shelf c T F₀ cold trail) (h : Reuse F₀ F₁ cold cool) :
    Shelf c T F₁ cool trail := by
  induction trail with
  | stop => trivial
  | first _ _ _ _ ih | second _ _ _ _ _ ih =>
    exact ⟨Hot.reuse v.1 h,ih v.2⟩

theorem Active.reuse (v : Active c T F₀ cold parent) (h : Reuse F₀ F₁ cold cool) :
    Active c T F₁ cool parent :=
  ⟨v.1.reuse h,v.2.reuse h⟩

theorem Hot.child (h : Hot c T F₀ cold scene) (w : Vault c T A m cold)
    (r : Watch T H A F₀
      (.start ⟨φ,childB B T c φ k U scene,trail⟩ m)) :
    Hot c T F₀ cold (childB B T c φ k U scene) := by
  obtain ⟨_,ψ,_,q⟩ := r
  have z := under.face q
  refine ⟨?_,?_⟩
  · cases scene with
    | root j =>
      simp only [childB,Face.left]
      split
      · exact h.1
      exact h.2
    | inner sl a =>
      simp only [childB,Face.left]
      split
      · exact h.1
      exact h.2
  cases scene <;> exact w.ordinal (Armed.peer z)

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
