import FastLDMI.Blocking.Pipe.Temperature

/-! Validity of delayed entries and active names under admissions, assignments and disjoint-set operations. -/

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

def accept (cold : X → Option I) (m : ActiveTape X I K) (a : X) :=
  if a ∈ m.book.used then cold else warm cold a

def installed (cold : X → Option I) (m : ActiveTape X I K) (j : Packet I X K) :=
  accept (accept cold m j.a) (m.admit j.a j.x) j.b

theorem Vault.write (u : Vault c T A m cold) :
    Vault c T A (m.write a₁ μ x hit) (warm cold a₁) := by
  refine ⟨u.anti,?_,?_⟩
  · intro a i w
    have d := u.valid _ _ (bypassed.warm _ _ w)
    have r : a ≠ a₁ := by intro e;subst a;simp [warm] at w
    refine ⟨d.1,?_,?_⟩
    · simpa [Tape.write,add,r] using d.2.1
    simpa [Tape.write,add,r] using d.2.2
  simp only [Tape.write,add]
  split
  · exact insert_subset_insert _ u.offered
  exact u.offered.trans (subset_insert ..)

theorem Vault.tie (u : Vault c T A m cold) :
    Vault c T A (tie m a₁ a₂) cold := ⟨u.anti,u.valid,u.offered⟩

theorem Vault.commit (u : Vault c T A m cold) :
    Vault c T A {m with child := n} cold := ⟨u.anti,u.valid,u.offered⟩

theorem Vault.load (u : Vault c T A m cold) :
    Vault c T A (c.load m a₁ a₂ e μ) (warm cold e) := by
  unfold Machine.load
  dsimp only
  split
  · exact Vault.tie u.write
  exact u.write

theorem Vault.repay (u : Vault c T A m cold) :
    Vault c T A (repay m loan) cold := by
  cases loan with
  | none => exact u
  | some => exact u.tie

theorem Vault.admit (u : Vault c T A m cold)
    (v : ∀ i ∈ T, c.ord i = a₁ → i ∈ F₀) :
    Vault c T A (m.admit a₁ x) (accept cold m a₁) ∧
      bypassed cold (accept cold m a₁) ∧ Available T F₀ (accept cold m a₁ a₁) := by
  unfold accept Tape.admit
  split
  next h =>
    refine ⟨u,fun _ _ q => q,?_⟩
    intro i t
    obtain ⟨w,_,p⟩ := u.valid _ _ t
    exact mem_inter.mpr ⟨v _ (p h) w,p h⟩
  exact ⟨u.write (μ:=m.spare) (hit:=false),bypassed.warm,.fresh⟩

theorem Vault.header {t : Option I} (u : Vault c T A m cold) :
    Vault c T A (j.start m) (installed cold m j) ∧
      Available T (grant c T F₀ (.item j skip,t)) (installed cold m j j.a) ∧
      Available T (grant c T F₀ (.item j skip,t)) (installed cold m j j.b) := by
  obtain ⟨v,_,l⟩ := u.admit (a₁:=j.a) (x:=j.x) (F₀:=grant c T F₀ (.item j skip,t))
    (fun _ w e => grant_a u.anti w e)
  obtain ⟨u₁,b,r⟩ := v.admit (a₁:=j.b) (x:=j.y) (F₀:=grant c T F₀ (.item j skip,t))
    (fun _ w e => grant_b u.anti w e)
  exact ⟨u₁,l.keep b,r⟩

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
