import FastLDMI.Blocking.Pipe.Diagonal

/-! The lane state only needs the restrictions of its current two vectors to the slab. The index sets governing a second child remain exactly equal. -/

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

variable {l l₀ l₁ l₂ : Lane I K}

structure Echo (H : Finset I) (l r : Lane I K) : Prop where
  left : l.l = r.l
  right : l.r = r.r
  peer : l.j = r.j
  values : Agrees H l.x r.x

theorem Echo.self (H : Finset I) (l : Lane I K) : Echo H l l :=
  ⟨rfl,rfl,rfl,.refl _ _⟩

theorem Echo.test (h : Echo H l l₁) (g : Scheme T H φ A) (u : Lane.Valid T H φ l) :
    probe o H l.screen (A l.j) = probe o H l₁.screen (block H A l₁.j) := by
  have r := Agrees.block g u.mem
  rw [←h.peer]
  exact Agrees.probe (by rw [Lane.screen,Lane.screen,←h.right];exact h.values.mask _) r

theorem Echo.first (h : Echo H l l₁) (g : Scheme T H φ A) (u : Lane.Valid T H φ l)
    (v : k ∈ H) :
    Echo H (Lane.first T φ A l k) (Lane.first T φ (block H A) l₁ k) := by
  have r := Agrees.block g u.mem
  have q := Agrees.block g (g.roots _ (g.later v)).1
  unfold Lane.first
  rw [←h.peer,←h.right]
  have z : Agrees H l.screen l₁.screen := by
    rw [Lane.screen,Lane.screen,←h.right];exact h.values.mask _
  have w := r k v
  split
  · next e =>
    rw [if_pos (w.symm.trans e)]
    unfold Lane.pair
    split
    · exact ⟨rfl,rfl,rfl,q⟩
    exact ⟨rfl,rfl,rfl,r⟩
  next e =>
    rw [if_neg (fun z => e (w.trans z))]
    exact ⟨rfl,rfl,rfl,r.later z v⟩

theorem Echo.second (h : Echo H l l₁) (g : Scheme T H φ A) (u : Lane.Valid T H φ l)
    (v : k ∈ H) :
    Echo H (Lane.second A l k U) (Lane.second (block H A) l₁ k U) := by
  have r := Agrees.block g u.mem
  unfold Lane.second
  rw [←h.peer,←h.left,←h.right]
  have w := r k v
  split
  · next e =>
    rw [if_pos (w.symm.trans e)]
    exact ⟨rfl,rfl,rfl,h.values⟩
  next e =>
    rw [if_neg (fun z => e (w.trans z))]
    exact ⟨rfl,rfl,rfl,r⟩

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
