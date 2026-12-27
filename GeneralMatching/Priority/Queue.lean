import GeneralMatching.Finish.Cleanup
import WeightedMatching.Trie.Winner

/-! 予約。優先度は次の事象の絶対時刻。キーごとに一件を保持する。 -/
namespace GM.Priority
open Finset WM Search Owner
noncomputable section

abbrev Offer (α : Type) := ℝ × α
abbrev Queue (α : Type) := Trie.T (Offer α)

variable {α : Type}

def earlier (x : Offer α × Offer α) := decide (x.1.1 ≤ x.2.1)
def best (x y : Option (Offer α)) := Trie.better earlier (x,y)
def put (n : ℕ) (q : Queue α) (u : ℕ) (a : Option (Offer α)) :=
  Trie.set (Trie.better earlier) n q u a

def Built (n : ℕ) (q : Queue α) := Trie.Built (Trie.better earlier) n q
def AtMost (z : Option (Offer α)) (t : ℝ) := ∃ a, z = some a ∧ a.1 ≤ t
structure Least (P : Offer α → Prop) (z : Option (Offer α)) : Prop where
  mem : ∀ {a}, z = some a → P a
  min : ∀ {a}, P a → AtMost z a.1

variable {n i j : ℕ} {a b : Offer α} {x y : Option (Offer α)} {q : Queue α} {t u : ℝ}

theorem AtMost.trans (h : AtMost x t) (le : t ≤ u) : AtMost x u := by
  obtain ⟨a,e,l⟩ := h; exact ⟨a,e,l.trans le⟩

theorem AtMost.le (h : AtMost x t) (eq : x = some a) : a.1 ≤ t := by
  obtain ⟨a',e,l⟩ := h
  exact (Option.some.inj (e.symm.trans eq)) ▸ l

theorem earlier_iff (a b : Offer α) : earlier (a,b) ↔ -b.1 ≤ -a.1 := by
  simp [earlier]

theorem best_mem (h : best x y = some a) : x = some a ∨ y = some a := by
  rcases Trie.select_mem x y earlier with e|e
  · exact .inl (e.symm.trans h)
  · exact .inr (e.symm.trans h)

theorem best_left (h : AtMost x t) : AtMost (best x y) t := by
  obtain ⟨a,rfl,l⟩ := h
  obtain ⟨b,e,le⟩ := Trie.select_left (score:=fun a => -a.1) earlier_iff a y
  exact ⟨b,e,(neg_le_neg_iff.mp le).trans l⟩

theorem best_right (h : AtMost y t) : AtMost (best x y) t := by
  obtain ⟨a,rfl,l⟩ := h
  obtain ⟨b,e,le⟩ := Trie.select_right (score:=fun a => -a.1) earlier_iff x a
  exact ⟨b,e,(neg_le_neg_iff.mp le).trans l⟩

@[simp] theorem put_self (n : ℕ) (q : Queue α) (i : ℕ) (x : Option (Offer α)) :
    Trie.get n (put n q i x) i = x := Trie.get_set_self ..

theorem put_other (hi : i < 2^n) (hj : j < 2^n) (ne : j ≠ i) :
    Trie.get n (put n q i x) j = Trie.get n q j := Trie.get_set_ne _ _ _ hi hj ne

theorem empty (n : ℕ) : Built n (.empty : Queue α) := Trie.built_empty rfl _

theorem Built.put (h : Built n q) (i : ℕ) (x : Option (Offer α)) : Built n (Priority.put n q i x) :=
  Trie.Built.set h i x

theorem Built.mem (h : Built n q) (eq : Trie.summary q = some a) :
    ∃ i < 2^n, Trie.get n q i = some a :=
  Trie.Built.mem h (fun x y => Trie.select_mem x y earlier) eq

theorem Built.min (h : Built n q) (hi : Trie.get n q i = some a) : AtMost (Trie.summary q) a.1 := by
  obtain ⟨b,e,l⟩ := Trie.Built.optimal (score:=fun a => -a.1) h earlier_iff hi
  exact ⟨b,e,neg_le_neg_iff.mp l⟩

theorem Built.pass (h : Built n q) (hi : AtMost (Trie.get n q i) t) :
    AtMost (Trie.summary q) t := by
  obtain ⟨a,e,l⟩ := hi
  exact (h.min e).trans l

end
end GM.Priority

