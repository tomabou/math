import FastLDMI.Blocking.Pipe.Traffic

/-! Well-formed branch admissions hold for all speculative input, including the part beyond the winning cut. Only an attached marker may enable a split. -/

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

theorem expand_self {t : Option I} : F₀ ⊆ expand F₀ t := by
  cases t with
  | none => exact Subset.refl _
  | some => exact subset_insert ..

theorem grant_self : F₀ ⊆ grant c T F₀ z :=
  expand_self.trans (expand_self.trans expand_self)

theorem grant_column (e : z.2 = some k) : k ∈ grant c T F₀ z := by
  unfold grant
  exact expand_self (expand_self (by rw [e];exact mem_insert_self ..))

theorem grant_a (o : StrictAnti c.ord) (w : i ∈ T) (e : c.ord i = j.a)
    {t : Option I} :
    i ∈ grant c T F₀ (.item j skip,t) := by
  unfold grant
  apply expand_self
  rw [preA,←e,invoice_get o.injective w]
  exact mem_insert_self ..

theorem grant_b (o : StrictAnti c.ord) (w : i ∈ T) (e : c.ord i = j.b)
    {t : Option I} :
    i ∈ grant c T F₀ (.item j skip,t) := by
  rw [grant,preB,←e,invoice_get o.injective w]
  exact mem_insert_self ..

theorem certified (g : Scheme T H φ A) :
    Attached T φ (grant c T F₀ z ∩ T) (certify T φ z) := by
  rcases z with ⟨tk,t⟩
  cases tk with
  | leaf | item => trivial
  | fork k =>
    rw [certify]
    split
    next h =>
      exact ⟨h.1,mem_inter.mpr ⟨grant_column h.2,(g.roots _ h.1).1⟩⟩
    trivial

def SchemeAt (T H : Finset I) (A : I → I → K) : Cursor I X K → Prop
  | .idle φ _ => Scheme T H φ A
  | _ => True

def Watch (T H : Finset I) (A : I → I → K) (F : Finset I) (src : Cursor I X K) :=
  SchemeAt T H A src ∧ ∃ φ, Scheme T H φ A ∧ Clear T φ (F ∩ T) src

theorem Watch.idle (h : Scheme T H φ A) :
    Watch T H A F₀ (.idle φ m) := ⟨h,φ,h,trivial⟩

theorem Watch.local (h : Watch (L \ S) H A F₀ src) :
    followB mode (restricted F₀ A) S L c src = followB mode A S L c src := by
  obtain ⟨_,φ,_,t⟩ := h
  exact (t.grow inter_subset_left).local

theorem watch_idle (h : Scheme T H φ A) :
    Watch T H A (grant c T F₀ z) (ingest φ m (screened T (.idle φ m) z)) := by
  rcases z with ⟨tk,t⟩
  cases tk with
  | item j b =>
    cases b with
    | false => exact .idle h
    | true => exact ⟨trivial,φ,h,rfl,trivial,trivial⟩
  | leaf | fork => exact .idle h

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
