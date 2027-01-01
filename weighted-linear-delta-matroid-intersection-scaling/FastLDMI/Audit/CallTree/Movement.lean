import FastLDMI.Audit.CallTree.Trial

/-! # Group and individual moves and the two search commands -/

namespace FastLDMI.CallTree
open Numeric Numeric.Dispatch Numeric.Machine
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 1800
set_option maxRecDepth 3000

variable {I K X A : Type} {t m : ℕ} {E : Engine t m I K X}
  {x y u v : Node t m X} {a b : Clock}
  {i j : Log E} {z : Zone} {P : Mask m}


variable (E)

inductive Common (z : Zone) (P : Mask m) : Arrows E where
  | go {x u v y d a b c}
      (test : Trial E z P x u d a) (up : Up E P false d u v b) (align : Align E v y c) :
      Common z P x y (a ++ b ++ c)

inductive Individual (P : Mask m) : Arrows E where
  | go {x u v y d a b p w c}
      (test : Ask E P true none x u d a) (up : Up E P true d u v b)
      (maximum : E.call v .maximum w p) (align : Align E ⟨v.tree,w⟩ y c) :
      Individual P x y (a ++ b ++ issue maximum ++ c)

def searchPre : Log E :=
  instructions E [.load,.load,.tag,.branch,.tag,.branch,.store]

theorem searchPre_eq : tally (searchPre E) = Clock.fields 2 1 2 := rfl

inductive Search (z : Zone) : Arrows E where
  | go {x y p v a}
      (run : E.call x (Engine.searchRequest z) y p)
      (norm : Align E ⟨x.tree,y⟩ v a) :
      Search z x v (searchPre E ++ issue run ++ a)

variable {E}

theorem Common.exists (h : E.Common z P x y a) : ∃ l, Common E z P x y l ∧ tally l = a := by
  cases h with
  | go t m n =>
    obtain ⟨_,r,rfl⟩ := Trial.exists t
    obtain ⟨_,s,rfl⟩ := Up.exists m
    obtain ⟨_,w,rfl⟩ := Align.exists n
    exact ⟨_,.go r s w,by rw [tally_append,tally_append]⟩

theorem Common.erase (h : Common E z P x y i) : E.Common z P x y (tally i) := by
  cases h with
  | go t m n =>
    rw [tally_append,tally_append]
    exact .go t.erase m.erase n.erase

theorem Common.unique (det : Deterministic E.op) (h : Common E z P x y i)
    (g : Common E z P x v j) : y = v ∧ i = j := by
  cases h with
  | go t m n =>
    cases g with
    | go a b c =>
      obtain ⟨rfl,rfl,rfl⟩ := t.unique det a
      obtain ⟨rfl,rfl⟩ := m.unique det b
      obtain ⟨rfl,rfl⟩ := n.unique det c
      exact ⟨rfl,rfl⟩

theorem Individual.exists (h : E.Individual P x y a) :
    ∃ l, Individual E P x y l ∧ tally l = a := by
  cases h with
  | go t m p n =>
    obtain ⟨_,r,rfl⟩ := Ask.exists t
    obtain ⟨_,s,rfl⟩ := Up.exists m
    obtain ⟨_,w,rfl⟩ := Align.exists n
    exact ⟨_,.go r s p w,by rw [tally_append,tally_append,tally_append,tally_issue]⟩

theorem Individual.erase (h : Individual E P x y i) : E.Individual P x y (tally i) := by
  cases h with
  | go t m p n =>
    rw [tally_append,tally_append,tally_append,tally_issue]
    exact .go t.erase m.erase p n.erase

theorem Individual.unique (det : Deterministic E.op) (h : Individual E P x y i)
    (g : Individual E P x v j) : y = v ∧ i = j := by
  cases h with
  | go t m p n =>
    cases g with
    | go a b q c =>
      obtain ⟨rfl,rfl,rfl⟩ := t.unique det a
      obtain ⟨rfl,rfl⟩ := m.unique det b
      obtain ⟨rfl,rfl⟩ := det p q
      obtain ⟨rfl,rfl⟩ := n.unique det c
      exact ⟨rfl,rfl⟩

theorem Search.exists (h : E.Search z x y a) : ∃ l, Search E z x y l ∧ tally l = a := by
  cases h with
  | go p n =>
    obtain ⟨_,w,rfl⟩ := Align.exists n
    exact ⟨_,.go p w,by rw [tally_append,tally_append,tally_issue,searchPre_eq];rfl⟩

theorem Search.erase (h : Search E z x y i) : E.Search z x y (tally i) := by
  cases h with
  | go p n =>
    rw [tally_append,tally_append,tally_issue,searchPre_eq]
    exact .go p n.erase

theorem Search.unique (det : Deterministic E.op) (h : Search E z x y i)
    (g : Search E z x v j) : y = v ∧ i = j := by
  cases h with
  | go p n =>
    cases g with
    | go q c =>
      obtain ⟨rfl,rfl⟩ := det p q
      obtain ⟨rfl,rfl⟩ := n.unique det c
      exact ⟨rfl,rfl⟩

end FastLDMI.CallTree
