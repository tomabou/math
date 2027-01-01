import FastLDMI.Blocking.Pipe.Warmed

/-! During a depth-first descent the left vector is a reference. An anonymous delayed vector must have its address already issued. A tagged vector may instead be supplied by the release channel. -/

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

def Delayed (c : Machine I X) (T : Finset I) (A : I → I → K)
    (F G : Finset I) (tag : Option X) (x : I → K) (p : Option I) :=
  ∀ i, p = some i → i ∈ T ∧ x = A i ∧
    match tag with
    | none => i ∈ F ∪ G
    | some a => c.ord i = a

def Stacked (c : Machine I X) (T : Finset I) (A : I → I → K)
    (F G : Finset I) : Hook I X K → List (Option I) → Prop
  | .stop, ps => ps = []
  | .tie _ _ h, ps => Stacked c T A F G h ps
  | .resume _ t x h, p::ps =>
    Delayed c T A F G t x p ∧ Stacked c T A F G h ps
  | .resume _ _ _ _, [] => False

theorem Delayed.more (v : Delayed c T A F₀ G₀ tag x key) (g : G₀ ⊆ G₁) :
    Delayed c T A F₀ G₁ tag x key := by
  intro i t
  obtain ⟨r,u,d⟩ := v i t
  refine ⟨r,u,?_⟩
  cases tag with
  | none => exact union_subset_union Subset.rfl g d
  | some => exact d

theorem Stacked.more (v : Stacked c T A F₀ G₀ hook pile) (g : G₀ ⊆ G₁) :
    Stacked c T A F₀ G₁ hook pile := by
  induction hook generalizing pile with
  | stop => exact v
  | tie _ _ _ ih => exact ih v
  | resume _ _ _ _ ih =>
    cases pile with
    | nil => exact False.elim v
    | cons => exact ⟨Delayed.more v.1 g, ih v.2⟩

theorem Vault.anonymous (v : Vault c T A m cold) (h : Available T F₀ (cold a₁)) :
    Delayed c T A F₀ G₀ none (m.book.val a₁) (cold a₁) := by
  intro i p
  obtain ⟨k,w⟩ := mem_inter.mp (h _ p)
  exact ⟨w,(v.valid _ _ p).2.1,mem_union_left _ k⟩

theorem Vault.tagged (v : Vault c T A m cold) (h : Available T T (cold a₁)) :
    Delayed c T A F₀ G₀ (some a₁) (m.book.val a₁) (cold a₁) := by
  intro i p
  exact ⟨(mem_inter.mp (h _ p)).1,(v.valid _ _ p).2.1,(v.valid _ _ p).1⟩

theorem Vault.release_y (v : Vault c T A m cold) (h : Available T T (cold e))
    (p : cold e = some i) :
    postB c T (signalB m e tag H x) = some i ∧ m.book.val e = A i := by
  obtain ⟨l,t,_⟩ := v.valid _ _ p
  subst e
  exact ⟨invoice_get v.anti.injective (mem_inter.mp (h _ p)).1,t⟩

theorem Delayed.release_x (v : Delayed c T A F₀ G₀ tag x key)
    (o : StrictAnti c.ord) (p : key = some i) :
    (i ∈ F₀ ∪ G₀ ∨ postA c T (signalB m e tag H x) = some i) ∧ x = A i := by
  obtain ⟨t,q,h⟩ := v _ p
  refine ⟨?_,q⟩
  cases tag with
  | none => exact .inl h
  | some a =>
    have d : c.ord i = a := h
    subst a
    exact .inr (invoice_get o.injective t)

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
