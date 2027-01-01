import FastLDMI.Audit.PriceOrder.Run

/-!
A trace grammar pins every signed comparison to the two key reads
serving it. A non-key block cannot read or compare any signed value.
-/

namespace FastLDMI.PriceOrder

variable {V : Type} {q : V → ℤ}

def fetch : Op V → Bool
  | .key .. => true
  | _ => false

def compare : Op V → Bool
  | .compare .. => true
  | _ => false

inductive Grouped (q : V → ℤ) : List (Op V) → Prop where
  | plain {l} : List.countP fetch l = 0 → List.countP compare l = 0 → Grouped q l
  | pair (i j : V) : Grouped q (test q i j).log
  | link {l r} : Grouped q l → Grouped q r → Grouped q (l ++ r)

theorem Grouped.cost {l : List (Op V)} (h : Grouped q l) :
    l.countP fetch = 2 * l.countP compare ∧ 7 * l.countP compare ≤ l.length := by
  induction h with
  | plain a b => simp [a,b]
  | pair i j => exact ⟨rfl,le_rfl⟩
  | link _ _ a b =>
    simp only [List.countP_append,List.length_append]
    omega

theorem counted (q : V → ℤ) (l : List V) : Grouped q (count l).log := by
  induction l with
  | nil => exact .plain rfl rfl
  | cons i l ih =>
    rw [count]
    exact .link (.link (.plain rfl rfl) ih) (.plain rfl rfl)

theorem split_group (q : V → ℤ) (n : ℕ) (l : List V) : Grouped q (cut n l).log := by
  induction n generalizing l with
  | zero => exact .plain rfl rfl
  | succ n ih =>
    cases l with
    | nil => exact .plain rfl rfl
    | cons i l =>
      rw [cut]
      exact .link (.link (.plain rfl rfl) (ih l)) (.plain rfl rfl)

theorem merged (q : V → ℤ) (n : ℕ) (l r : List V) :
    Grouped q (merge q n l r).log := by
  induction n generalizing l r with
  | zero => exact .plain rfl rfl
  | succ n ih =>
    cases l with
    | nil => exact .plain rfl rfl
    | cons i l =>
      cases r with
      | nil => exact .plain rfl rfl
      | cons j r =>
        have a : Grouped q (if (test q i j).value then merge q n l (j::r)
            else merge q n (i::l) r).log := by
          split <;> apply ih
        rw [merge]
        exact .link (.link (.link (.link (.plain rfl rfl) (.pair i j))
          (.plain rfl rfl)) a) (.plain rfl rfl)

theorem divided (q : V → ℤ) (k n : ℕ) (l : List V) :
    Grouped q (divide q k n l).log := by
  induction k generalizing n l with
  | zero => exact .plain rfl rfl
  | succ k ih =>
    rw [divide]
    split
    · exact .plain rfl rfl
    exact .link (.link (.link (.link (.link (.link (.link (.link
      (.plain rfl rfl) (split_group _ _ _)) (.plain rfl rfl)) (ih _ _))
      (.plain rfl rfl)) (ih _ _)) (.plain rfl rfl)) (merged _ _ _ _)) (.plain rfl rfl)

theorem grouped (q : V → ℤ) (l : List V) : Grouped q (run q l).log := by
  rw [run]
  exact .link (.link (.link (.link (.plain rfl rfl) (counted ..)) (.plain rfl rfl))
    (divided ..)) (.plain rfl rfl)

end FastLDMI.PriceOrder
