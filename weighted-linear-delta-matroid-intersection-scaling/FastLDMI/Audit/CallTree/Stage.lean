import FastLDMI.Audit.CallTree.Pick
import FastLDMI.Audit.CallTree.Precount

/-! # One stage of a price interval -/

namespace FastLDMI.CallTree
open Numeric Numeric.Dispatch Numeric.Machine
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 1800
set_option maxRecDepth 3000

variable {I K X A : Type} {t m : ℕ} {E : Engine t m I K X}
  {x y u v : Node t m X} {a b : Clock}
  {i j : Log E} {z : Zone} {P : Mask m}


variable (E)

inductive After (z : Zone) (x : Node t m X) :
    Choice → Node t m X → Route m → Log E → Prop where
  | cut : After z x .cut x .cut (pairTransfer E)
  | retry : After z x .retry x .again (pairTransfer E)
  | choose {y r a} (run : Pick E z x y r a) : After z x .choose y r a

inductive Stage (w : Window) : StageArrows E where
  | go {x v y r a c}
      (search : Search E w.zone x v a)
      (after : After E w.zone v (afterSearch E w (beforeSearch E x).value v).value y r c) :
      Stage w x y r (operations E (beforeSearch E x) ++ a ++
        operations E (afterSearch E w (beforeSearch E x).value v) ++ c)

variable {E} {r s : Route m} {k : Choice} {w : Window}

theorem After.exists (h : E.After z x k y r a) :
    ∃ l, After E z x k y r l ∧ tally l = a := by
  cases h with
  | cut => exact ⟨_,.cut,pairTransfer_eq _⟩
  | retry => exact ⟨_,.retry,pairTransfer_eq _⟩
  | choose p =>
    obtain ⟨_,g,rfl⟩ := Pick.exists p
    exact ⟨_,.choose g,rfl⟩

theorem After.erase (h : After E z x k y r i) : E.After z x k y r (tally i) := by
  cases h with
  | cut => exact .cut
  | retry => exact .retry
  | choose p => exact .choose p.erase

theorem After.unique (det : Deterministic E.op) (h : After E z x k y r i)
    (g : After E z x k v s j) : y = v ∧ r = s ∧ i = j := by
  cases h with
  | cut | retry => cases g; exact ⟨rfl,rfl,rfl⟩
  | choose a =>
    cases g with
    | choose b => exact a.unique det b

theorem Stage.exists (h : E.Stage w x y r a) : ∃ l, Stage E w x y r l ∧ tally l = a := by
  cases h with
  | go p q =>
    obtain ⟨_,s,rfl⟩ := Search.exists p
    rw [←after_out] at q
    obtain ⟨_,g,rfl⟩ := After.exists q
    exact ⟨_,.go s g,by rw [tally_append,interleave]⟩

theorem Stage.erase (h : Stage E w x y r i) : E.Stage w x y r (tally i) := by
  cases h with
  | go p q =>
    rw [after_out] at q
    rw [tally_append,interleave]
    exact .go p.erase q.erase

theorem Stage.unique (det : Deterministic E.op) (h : Stage E w x y r i)
    (g : Stage E w x v s j) : y = v ∧ r = s ∧ i = j := by
  cases h with
  | go a b =>
    cases g with
    | go c d =>
      obtain ⟨rfl,rfl⟩ := a.unique det c
      obtain ⟨rfl,rfl,rfl⟩ := b.unique det d
      exact ⟨rfl,rfl,rfl⟩

end FastLDMI.CallTree
