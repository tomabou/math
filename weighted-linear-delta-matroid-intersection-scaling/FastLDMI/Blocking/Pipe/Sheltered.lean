import FastLDMI.Blocking.Pipe.ProxyB

/-! The column-reference stack mirrors exactly the suspended resumes. The funded set G is a proof variable for B's own already issued column tickets. -/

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

def Sheltered (c : Machine I X) (T : Finset I) (A : I → I → K)
    (F G : Finset I) (cold : X → Option I) :
    List (Option I) → Cursor I X K → Prop
  | ps,.idle _ m => Vault c T A m cold ∧ ps = []
  | ps,.start q m | ps,.read q m | ps,.bottom q m | ps,.branch q m _
  | ps,.swallow q m _ _ | ps,.confirm q m _ =>
    Vault c T A m cold ∧ Active c T F cold q ∧ ps = []
  | ps,.flat q m a b =>
    Vault c T A m cold ∧ Active c T F cold q ∧ ps = [] ∧
    Available T F (cold a) ∧ Available T F (cold b)
  | p::ps,.walk q m _ e t x h =>
    Vault c T A m cold ∧ Active c T F cold q ∧ Available T T (cold e) ∧
    Delayed c T A F G t x p ∧ Stacked c T A F G h ps
  | [],.walk _ _ _ _ _ _ _ => False
  | ps,.pop q m _ e h =>
    Vault c T A m cold ∧ Active c T F cold q ∧ Available T T (cold e) ∧
    Stacked c T A F G h ps
  | ps,.back _ m h _ => Vault c T A m cold ∧ Shelf c T F cold h ∧ ps = []

def admissionBits (cold : X → Option I) (s : Cursor I X K) (tk : Chit I X K) :=
  match s,tk with
  | .idle _ m,.item j _ => installed cold m j
  | _,_ => cold

theorem sheltered_ingest (v : Vault c T A m cold) :
    Sheltered c T A (grant c T F₀ z) G₀ (admissionBits cold (.idle φ m) z.1)
      [] (ingest φ m z.1) := by
  rcases z with ⟨k,t⟩
  cases k with
  | leaf | fork => exact ⟨v,rfl⟩
  | item j s =>
    obtain ⟨u,w⟩ := v.header (F₀:=F₀) (t:=t) (skip:=s) (j:=j)
    cases s with
    | false => exact ⟨u,rfl⟩
    | true => exact ⟨u,⟨w,trivial⟩,rfl⟩

theorem sheltered_dig (v : Vault c T A m cold) (a : Active c T F₀ cold parent) :
    Sheltered c T A (grant c T F₀ z) G₀ cold [] (dig parent m tk) := by
  have w := a.reuse (Reuse.update (grant_self (z:=z) (T:=T) (c:=c)))
  cases tk <;> exact ⟨v,w,rfl⟩

theorem sheltered_eat (v : Vault c T A m cold) (a : Active c T F₀ cold parent) :
    Sheltered c T A (grant c T F₀ z) G₀ cold [] (eat parent m n V tk) := by
  have w := a.reuse (Reuse.update (grant_self (z:=z) (T:=T) (c:=c)))
  cases tk <;> cases n <;> exact ⟨v,w,rfl⟩

theorem Sheltered.need (v : Sheltered c (L \ S) A F₀ G₀ cold pile src)
    (e : followB mode A S L c src = .need get) :
    Sheltered c (L \ S) A (grant c (L \ S) F₀ z) G₀ (admissionBits cold src z.1) pile
      (get (screened (L \ S) src z)) := by
  cases src with
  | idle =>
    rw [followB] at e;cases e
    obtain ⟨u,rfl⟩ := v
    exact sheltered_ingest u
  | read =>
    rw [followB] at e;cases e
    obtain ⟨u,w,rfl⟩ := v
    exact sheltered_dig u w
  | swallow =>
    rw [followB] at e;cases e
    obtain ⟨u,w,rfl⟩ := v
    exact sheltered_eat u w
  | walk => rw [followB,descent] at e;split at e <;> contradiction
  | _ => rw [followB] at e;contradiction

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
