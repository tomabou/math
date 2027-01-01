import FastLDMI.Audit.CallTree.Opening

/-! # Closing and serializing one complete observation period -/

namespace FastLDMI.CallTree
open Numeric Numeric.Dispatch Numeric.Machine
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 1800
set_option maxRecDepth 3000

variable {I K X A : Type} {t m : ℕ} {E : Engine t m I K X}
  {x y u v : Node t m X} {a b : Clock}
  {i j : Log E} {z : Zone} {P : Mask m}


variable (E)

inductive Finish : Route m → Arrows E where
  | cut {x v p} (release : E.call x .release v p) :
      Finish .cut x ⟨x.tree,v⟩ (issue release ++ routeTest E)
  | special {x v p P y a} (release : E.call x .release v p)
      (individual : Individual E P ⟨x.tree,v⟩ y a) :
      Finish (.special P) x y (issue release ++ routeTest E ++ a)

inductive Epoch : Arrows E where
  | go {x u v y r a b c}
      (start : Opening E x u a) (loop : Loop E (enter E x).value u v r b)
      (close : Finish E r v y c) : Epoch x y (a ++ b ++ c)

variable {E} {r : Route m}

theorem Finish.exists (h : E.Finish r x y a) : ∃ l, Finish E r x y l ∧ tally l = a := by
  cases h with
  | cut p =>
    exact ⟨_,.cut p,by rw [tally_append,tally_issue,routeTest_eq];rfl⟩
  | special p h =>
    obtain ⟨_,g,rfl⟩ := Individual.exists h
    exact ⟨_,.special p g,by rw [tally_append,tally_append,tally_issue,routeTest_eq];rfl⟩

theorem Finish.erase (h : Finish E r x y i) : E.Finish r x y (tally i) := by
  cases h with
  | cut p =>
    rw [tally_append,tally_issue,routeTest_eq]
    exact .cut p
  | special p h =>
    rw [tally_append,tally_append,tally_issue,routeTest_eq]
    exact .special p h.erase

theorem Finish.unique (det : Deterministic E.op) (h : Finish E r x y i)
    (g : Finish E r x v j) : y = v ∧ i = j := by
  cases h with
  | cut p =>
    cases g with
    | cut q =>
      obtain ⟨rfl,rfl⟩ := det p q
      exact ⟨rfl,rfl⟩
  | special p a =>
    cases g with
    | special q b =>
      obtain ⟨rfl,rfl⟩ := det p q
      obtain ⟨rfl,rfl⟩ := a.unique det b
      exact ⟨rfl,rfl⟩

theorem Epoch.exists (h : E.Epoch x y a) : ∃ l, Epoch E x y l ∧ tally l = a := by
  cases h with
  | go p q r =>
    rw [←enter_out] at q
    obtain ⟨_,g,rfl⟩ := Opening.exists p
    obtain ⟨_,b,rfl⟩ := Loop.exists q
    obtain ⟨_,d,rfl⟩ := Finish.exists r
    exact ⟨_,.go g b d,by rw [tally_append,tally_append]⟩

theorem Epoch.erase (h : Epoch E x y i) : E.Epoch x y (tally i) := by
  cases h with
  | go p q r =>
    rw [enter_out] at q
    rw [tally_append,tally_append]
    exact .go p.erase q.erase r.erase

theorem Epoch.unique (det : Deterministic E.op) (h : Epoch E x y i)
    (g : Epoch E x v j) : y = v ∧ i = j := by
  cases h with
  | go p q r =>
    cases g with
    | go a b c =>
      obtain ⟨rfl,rfl⟩ := p.unique det a
      obtain ⟨rfl,rfl,rfl⟩ := q.unique det b
      obtain ⟨rfl,rfl⟩ := r.unique det c
      exact ⟨rfl,rfl⟩

end FastLDMI.CallTree
