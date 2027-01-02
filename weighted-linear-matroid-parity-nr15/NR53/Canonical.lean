import NR53.Prune

/-! Canonicalization of the numerical tree after a tightening or move.
Parallel cuts are detected only on the current live singleton set. -/
set_option autoImplicit false
namespace NR53.Prices
open Finset Locations
variable {r e : ℕ} {D : Prices r e} {S : Selection r}

def Nested (D : Prices r e) :=
  ∀ i j, D.side i ⊆ D.side j ∨ D.side j ⊆ D.side i ∨ Disjoint (D.side i) (D.side j)

def Simple (D : Prices r e) (S : Selection r) :=
  ∀ i ∈ D.live, ∀ j ∈ D.live,
    (∀ x ∈ S, ∀ y ∈ S, sep D x y i ↔ sep D x y j) → i = j

theorem Nested.folded (a : D.Nested) (f : Fin e → Fin e) : (D.fold f).Nested := a

theorem Nested.moved (a : D.Nested) {v : ℕ} (G : Locations r e v) (u : Fin v → ℕ) :
    (G.move D u).Nested := a

theorem Simple.distinct (s : D.Simple S) {i j : Fin e}
    (hi : i ∈ D.live) (hj : j ∈ D.live) (eq : D.side i = D.side j) : i = j :=
  s i hi j hj (by intros; simp only [sep,eq])

theorem odd_region (a : D.oddSides S) {i : Fin e} (hi : i ∈ D.live) :
    (S ∩ D.side i).card % 2 = 1 := a i (mem_live.mp hi).ne'

theorem region_nonempty (a : D.oddSides S) {i : Fin e} (hi : i ∈ D.live) :
    (D.side i).Nonempty := by
  have := odd_region a hi
  have g : (S ∩ D.side i).Nonempty := card_pos.mp (by omega)
  exact g.mono inter_subset_right

theorem region_proper (a : D.oddSides S) (ev : S.card % 2 = 0)
    {i : Fin e} (hi : i ∈ D.live) : D.side i ≠ univ := by
  intro eq
  have x := odd_region a hi
  rw [eq,inter_univ,ev] at x
  contradiction

end NR53.Prices
