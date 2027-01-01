import FastLDMI.Blocking.Pipe.Escrow

/-! Replacing a name cannot create a hard read. A previously unnamed continuation is delayed until a corresponding ordinary reference has been issued. -/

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

theorem Vault.choice (v : Vault c T A m cold) (h : c.proxy m a₁ = some a₂) :
    Available T T (cold a₂) := by
  have r := c.slot.peak_max (m.listed.filter fun z => m.book.key z = m.book.key a₁)
  unfold Machine.proxy find at h
  rw [h] at r
  exact v.entry (mem_filter.mp r.1).1

theorem Vault.replace (v : Vault c T A m cold) (h : Available T (F₀ ∪ G₀) (cold a₁)) :
    Delayed c T A F₀ G₀ (c.proxy m a₁) (m.book.val (c.replace m a₁))
      (cold (c.replace m a₁)) ∧
    Available T T (cold (c.replace m a₁)) := by
  change Delayed _ _ _ _ _ _ (m.book.val ((c.proxy m a₁).getD a₁))
    (cold ((c.proxy m a₁).getD a₁)) ∧ Available _ _ (cold ((c.proxy m a₁).getD a₁))
  cases e : c.proxy m a₁ with
  | none =>
    refine ⟨?_,?_⟩
    · intro i w
      obtain ⟨g,t⟩ := mem_inter.mp (h _ w)
      exact ⟨t,(v.valid _ _ w).2.1,g⟩
    intro i w
    have t := (mem_inter.mp (h _ w)).2
    exact mem_inter.mpr ⟨t,t⟩
  | some a =>
    have w := v.choice e
    exact ⟨v.tagged w,w⟩

theorem Vault.descend (v : Vault c T A m cold)
    (g : Scheme T c.H c.base A) (w : (c.deck m e).scan m.book x = some i) :
    Delayed c T A F₀ (insert (c.base i) G₀) ((c.deck m e).proxy m.book i)
      ((c.deck m e).value m.book i) (cold ((c.deck m e).which m.book i)) := by
  have z : i ∈ c.H := (Deck.scan_some w).1
  have h : c.base i ∈ T := (g.roots _ (g.later z)).1
  exact (v.replace (a₁:=c.ord (c.base i))
    (v.ordinal (mem_inter.mpr ⟨mem_union_right _ (mem_insert_self ..),h⟩))).1

def weak (c : Machine I X) (A : I → I → K) (x : I → K) : Option I → I → K
  | none => x
  | some i => block c.H A i

theorem Delayed.visible (v : Delayed c T A F₀ G₀ tag x key)
    (g : Scheme T c.H c.base A) : Agrees c.H x (weak c A x key) := by
  cases key with
  | none => exact .refl _ _
  | some i =>
    obtain ⟨t,rfl,_⟩ := v _ rfl
    exact .block g t

theorem Delayed.scan (v : Delayed c T A F₀ G₀ tag x key)
    (g : Scheme T c.H c.base A) :
    (c.deck m e).scan m.book (weak c A x key) = (c.deck m e).scan m.book x := by
  have u := v.visible g
  unfold Deck.scan
  congr 1
  ext i
  simp only [Deck.unmet,Machine.deck]
  by_cases t : i ∈ c.H
  · simp only [u _ t]
  simp [t]

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
