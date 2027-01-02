import NR15.Flag.Passage

/-! Paying for level-one intervals which follow prices rather than
positions. At a free step one of the two prices strictly increases
and its new value is the pivot. Prices are already translated by
the cumulative length. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Flag.Price
open Finset
open scoped Classical

def distance (r p : ℤ) : ℕ :=
  if p < r then 3 else if p = r then 1 else 0

def credit (r p q : ℤ) := distance r p + distance r q + (if p = r then 1 else 0)

def Move (p q a b t : ℤ) :=
  t < a ∧ ((p = t ∧ b = q) ∨ (q = t ∧ b = p))

def Touch (r p a t : ℤ) := (t ≤ r ∧ r ≤ a) ∨ r = p

theorem cap (r p q : ℤ) : credit r p q ≤ 7 := by
  unfold credit distance
  split_ifs <;> omega

variable {r p q a b t : ℤ} {k L : ℕ} {h : Prop}

theorem paid_distance (u : t < a) (r : ℤ) :
    distance r a + (if a = r then 1 else 0) +
      (if t ≤ r ∧ r ≤ a then 1 else 0) ≤ distance r t := by
  unfold distance
  split_ifs <;> omega

theorem paid_move (m : Move p q a b t) (d : h → Touch r p a t) :
    credit r a b + (if h then 1 else 0) ≤ credit r p q := by
  have e := paid_distance m.1 r
  have z : (if h then 1 else 0) ≤ (if t ≤ r ∧ r ≤ a then 1 else 0) +
      (if p = r then 1 else 0 : ℕ) := by
    unfold Touch at d
    by_cases u : h
    · have := d u
      split_ifs <;> omega
    simp [u]
  unfold credit
  rcases m.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

structure Bound (r p q a b t : ℤ) (k : ℕ) (hit : Prop) : Prop where
  move : k = 0 → Move p q a b t
  touch : k = 0 → hit → Touch r p a t

theorem Bound.next (d : Bound r p q a b t k h) :
    credit r a b + (if h then 1 else 0) ≤ credit r p q + 8*k := by
  by_cases u : k = 0
  · exact (paid_move (d.move u) (d.touch u)).trans (Nat.le_add_right _ _)
  have v := cap r a b
  split <;> omega

end NR15.Flag.Price

