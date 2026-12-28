import GMP.Queries.Channels.Answer

/-!
# Step functions of the earlier pivot columns

The map H only occurs in the proof. Additivity is enough, so
there is no requirement that the algorithm form a Schur inverse
or multiply it by a vector in order to search the index.
-/

namespace GMP.Queries.Channels

open Anchor (Item Cuts Respects)
open Keys (Bit)

variable {R I : Type} {c L : ℕ} {P : Item R → Prop} {D : Cuts}
  {r : R → Bit} {t : R → List ℕ} {ys : List ℕ}

theorem contacts_left (xs us ys : List ℕ) :
    contacts (xs++us) ys = contacts xs ys + contacts us ys := by
  induction ys with
  | nil => simp [contacts,Tour.query]
  | cons y ys ih =>
    simp only [contacts,Tour.query,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    simp only [Tour.test,List.map_append,List.sum_append]
    exact add_add_add_comm _ _ _ _

theorem scalar_flat {ys : List ℕ} (cut : ∀ q ∈ ys, D c q) :
    Flat D c L (fun i => contacts [i] ys) := by
  intro i _ j _ eq
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  simp [Tour.test,Tour.cmp,eq _ (cut q hq)]

structure Additive (H : (I → Bit) → Bit) : Prop where
  zero : H 0 = 0
  add : ∀ x y, H (x+y) = H x + H y

variable {H : (I → Bit) → Bit}

theorem Additive.total (h : Additive H) (p : I → List ℕ) (xs : List ℕ) :
    H (fun j => contacts xs (p j)) =
      sumOn (fun i => H (fun j => contacts [i] (p j))) xs := by
  induction xs with
  | nil =>
    have e : (fun j => contacts [] (p j)) = 0 := by
      funext j
      have e := contacts_left [] [] (p j)
      exact add_left_cancel (show contacts [] (p j) + contacts [] (p j) =
        contacts [] (p j)+0 by rw [add_zero]; exact e.symm)
    rw [e,h.zero]
    rfl
  | cons i xs ih =>
    have e : (fun j => contacts (i::xs) (p j)) =
        (fun j => contacts [i] (p j))+(fun j => contacts xs (p j)) :=
      funext fun j => contacts_left [i] _ _
    rw [e,h.add,ih]
    rfl

theorem by_columns (p : I → List ℕ) (h : Additive H) (cut : ∀ j, ∀ q ∈ p j, D c q)
    (current : ∀ i, P (c,i) →
      r i = contacts (t i) ys + H (fun j => contacts (t i) (p j))) :
    Lift D c L t ys P r := by
  refine ⟨fun i => H (fun j => contacts [i] (p j)),?_,?_⟩
  · intro i hi k hk eq
    exact congrArg H (funext fun j => scalar_flat (cut j) i hi k hk eq)
  · intro i active
    rw [current _ active,h.total]

end GMP.Queries.Channels
