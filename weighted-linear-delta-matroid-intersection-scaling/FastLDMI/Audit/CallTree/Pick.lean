import FastLDMI.Audit.CallTree.Decision

/-! # Reading the sizes response and selecting the next movement -/

namespace FastLDMI.CallTree
open Numeric Numeric.Dispatch Numeric.Machine
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 1800
set_option maxRecDepth 3000

variable {I K X A : Type} {t m : ℕ} {E : Engine t m I K X}
  {x y u v : Node t m X} {a b : Clock}
  {i j : Log E} {z : Zone} {P : Mask m}


variable (E)

abbrev StageArrows (E : Engine t m I K X) :=
  Node t m X → Node t m X → Route m → Log E → Prop

inductive Pick (z : Zone) : StageArrows E where
  | special {x v p}
      (sizes : E.call x .sizes v p)
      (tag : (select E ⟨x.tree,v⟩).value.1 = .individual) :
      Pick z x ⟨x.tree,v⟩ (.special (select E ⟨x.tree,v⟩).value.2)
        (issue sizes ++ choiceLog E ⟨x.tree,v⟩)
  | common {x v p y a}
      (sizes : E.call x .sizes v p)
      (tag : (select E ⟨x.tree,v⟩).value.1 ≠ .individual)
      (run : Common E z (select E ⟨x.tree,v⟩).value.2 ⟨x.tree,v⟩ y a) :
      Pick z x y .again (issue sizes ++ choiceLog E ⟨x.tree,v⟩ ++ a)

variable {E} {r s : Route m}

theorem selection_cost {w : X} {p : ℕ} (run : E.call x .sizes w p) :
    tally (issue run ++ choiceLog E ⟨x.tree,w⟩) = E.selectionClock ⟨x.tree,w⟩ p := by
  rw [tally_append,tally_issue,choiceLog_eq,Engine.selectionClock,clock_assoc]

theorem Pick.exists (h : E.Pick z x y r a) :
    ∃ l, Pick E z x y r l ∧ tally l = a := by
  cases h with
  | special p tag =>
    rw [←select_out] at tag ⊢
    exact ⟨_,.special p tag,selection_cost p⟩
  | common p tag run =>
    rw [←select_out] at tag run
    obtain ⟨_,u,rfl⟩ := Common.exists run
    exact ⟨_,.common p tag u,by rw [tally_append,selection_cost]⟩

theorem Pick.erase (h : Pick E z x y r i) : E.Pick z x y r (tally i) := by
  cases h with
  | special p tag =>
    rw [select_out] at tag ⊢
    rw [selection_cost]
    exact .special p tag
  | common p tag run =>
    rw [select_out] at tag run
    rw [tally_append,selection_cost]
    exact .common p tag run.erase

theorem Pick.unique (det : Deterministic E.op) (h : Pick E z x y r i)
    (g : Pick E z x v s j) : y = v ∧ r = s ∧ i = j := by
  cases h with
  | special p tag =>
    cases g with
    | special q _ =>
      obtain ⟨rfl,rfl⟩ := det p q
      exact ⟨rfl,rfl,rfl⟩
    | common q u _ =>
      obtain ⟨rfl,rfl⟩ := det p q
      exact False.elim (u tag)
  | common p tag a =>
    cases g with
    | special q u =>
      obtain ⟨rfl,rfl⟩ := det p q
      exact False.elim (tag u)
    | common q _ b =>
      obtain ⟨rfl,rfl⟩ := det p q
      obtain ⟨rfl,rfl⟩ := a.unique det b
      exact ⟨rfl,rfl,rfl⟩

end FastLDMI.CallTree
