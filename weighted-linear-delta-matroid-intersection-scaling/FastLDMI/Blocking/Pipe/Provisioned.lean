import FastLDMI.Blocking.Pipe.WarmWalk

/-! The direct and stack permission invariants hold together at each step of the B machine, including arbitrary speculative extensions. -/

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

theorem Sheltered.give (v : Sheltered c (L \ S) A F₀ G₀ cold pile src)
    (g : Scheme (L \ S) c.H c.base A) (p : Watch (L \ S) c.H A F₀ src)
    (e : followB mode A S L c src = .give ep dst) :
    Sheltered c (L \ S) A F₀ (expand G₀ ep.column)
      (metadata c L A cold pile src).1 (metadata c L A cold pile src).2 dst := by
  have y := p.give e
  cases src with
  | idle | read | swallow => rw [followB] at e;contradiction
  | start =>
    rw [followB] at e;cases e
    obtain ⟨u,a,_⟩ := v
    exact sheltered_start u a
  | branch =>
    rw [followB] at e;cases e
    obtain ⟨u,a,_⟩ := v
    exact sheltered_branch u a p y
  | bottom =>
    rw [followB] at e;cases e
    obtain ⟨u,a,_⟩ := v
    exact sheltered_bottom u a
  | flat =>
    rw [followB] at e;cases e
    obtain ⟨u,a,_,l,_⟩ := v
    exact sheltered_flat u a l
  | walk =>
    cases pile with
    | nil => exact False.elim v
    | cons k ps =>
      obtain ⟨u,a,h,t,r⟩ := v
      exact sheltered_descent u a h t r g e
  | pop =>
    rw [followB] at e;cases e
    obtain ⟨u,a,h,t⟩ := v
    exact sheltered_pop u a h t
  | confirm =>
    rw [followB] at e;cases e
    obtain ⟨u,a,b⟩ := v
    exact ⟨u.tie,a.2,b⟩
  | back =>
    rw [followB] at e;cases e
    obtain ⟨u,a,rfl⟩ := v
    exact sheltered_after u a y

structure Provisioned (c : Machine I X) (T : Finset I) (A : I → I → K)
    (F G : Finset I) (cold : X → Option I) (ps : List (Option I)) (src : Cursor I X K) :
    Prop where
  diag : Scheme T c.H c.base A
  access : Watch T c.H A F src
  memory : Sheltered c T A F G cold ps src

theorem Provisioned.initial (g : Scheme T c.H c.base A) (o : StrictAnti c.ord) :
    Provisioned c T A ∅ ∅ (frozen c) [] (rearStart c A T μ) :=
  ⟨g,.idle g,.initial o,rfl⟩

theorem Provisioned.need (u : Provisioned c (L \ S) A F₀ G₀ cold pile src)
    (e : followB mode A S L c src = .need get) :
    Provisioned c (L \ S) A (grant c (L \ S) F₀ z) G₀ (admissionBits cold src z.1) pile
      (get (screened (L \ S) src z)) :=
  ⟨u.diag,u.access.need e,u.memory.need e⟩

theorem Provisioned.give (u : Provisioned c (L \ S) A F₀ G₀ cold pile src)
    (e : followB mode A S L c src = .give ep dst) :
    Provisioned c (L \ S) A F₀ (expand G₀ ep.column)
      (metadata c L A cold pile src).1 (metadata c L A cold pile src).2 dst :=
  ⟨u.diag,u.access.give e,u.memory.give u.diag u.access e⟩

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
