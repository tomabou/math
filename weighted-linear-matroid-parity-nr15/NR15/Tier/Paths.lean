import NR15.Tier.Merge
import Mathlib.Data.Nat.Log

/-!
The strengthened support invariant. It pays the Hamming distance of
a connecting graph only on a prescribed set of coordinates. This is
important when proof-only dummy pairs have been added.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Incidence
open Finset
variable {I J V : Type} [DecidableEq I]

abbrev Wires (I : Type) := Finset (Finset I × Finset I)

def diff (K x y : Finset I) := K.filter (fun i => bits x i ≠ bits y i)
def distance (K x y : Finset I) := (diff K x y).card
def length (K : Finset I) (E : Wires I) :=
  ∑ e ∈ E, distance K e.1 e.2

def Connects (E : Wires I) (s : Set (Finset I)) : Prop :=
  ∀ f : Finset I → Bool, (∀ e ∈ E, f e.1 = f e.2) →
    ∀ x ∈ s, ∀ y ∈ s, f x = f y

def Route (d : Finset I) (s : Finset (Finset I)) : Prop :=
  ∀ K, ∃ E, Connects E s ∧ length K E ≤ (d ∩ K).card * (Nat.log 2 d.card + 1)

theorem distance_le (K : Finset I) {x y d : Finset I}
    (h : ∀ i, i ∉ d → (i ∈ x ↔ i ∈ y)) :
    distance K x y ≤ (d ∩ K).card := by
  apply card_le_card
  intro i hi
  obtain ⟨m,n⟩ := mem_filter.mp hi
  refine mem_inter.mpr ⟨?_,m⟩
  by_contra q
  exact n (by simp [bits,h i q])

theorem union_cost [DecidableEq V] (a b : Finset V) (f : V → ℕ) :
    ∑ x ∈ a ∪ b, f x ≤ ∑ x ∈ a, f x + ∑ x ∈ b, f x :=
  (Nat.le_add_right _ _).trans_eq sum_union_inter

theorem join_cost [DecidableEq V] (s : Finset J) (a : J → Finset V) (f : V → ℕ) :
    ∑ x ∈ s.biUnion a, f x ≤ ∑ j ∈ s, ∑ x ∈ a j, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s n ih =>
    rw [biUnion_insert,sum_insert n]
    exact (union_cost _ _ _).trans (Nat.add_le_add_left ih _)

theorem image_cost [DecidableEq V] (s : Finset J) (a : J → V) (f : V → ℕ) :
    ∑ x ∈ s.image a, f x ≤ ∑ j ∈ s, f (a j) := by
  have e : s.image a = s.biUnion (fun j => {a j}) := by ext; simp [eq_comm]
  rw [e]
  simpa using join_cost s (fun j => {a j}) f

theorem leaf_route (i : I) (x : Finset I) : Route {i} {x,insert i x} := by
  intro K
  refine ⟨{(x, insert i x)},?_,?_⟩
  · intro f h y hy z hz
    have t : f x = f (insert i x) := h _ (mem_singleton_self _)
    simp at hy hz
    rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;> simp_all
  · rw [length,sum_singleton]
    refine le_trans (distance_le K ?_) (Nat.le_mul_of_pos_right _ (by omega))
    intro j n
    have e : j ≠ i := by simpa using n
    simp [e]

end NR15.Tier.Incidence
