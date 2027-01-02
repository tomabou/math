import NR53.Canonical
import NR53.Axial

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Range
variable {r e : ℕ} {D : Prices r e}

def distinguishes (S : Selection r) (x y z w : Fin r) :=
  (x ∈ S ↔ z ∈ S) ∧ (y ∈ S ↔ w ∈ S) ∧ ¬(x ∈ S ↔ y ∈ S)

theorem compatible (u : D.Nested) (x y z w : Fin r) (a : Fin e)
    (q : distinguishes (D.side a) x y z w) :
    ∀ b, ¬distinguishes (D.side b) x y w z := by
  intro b t
  unfold distinguishes at q t
  rcases u a b with h|h|h
  · by_cases u : x ∈ D.side a
    · exact t.2.2 (iff_of_true (h u) (t.2.1.mpr (h (q.1.mp u))))
    have z : y ∈ D.side a := by by_contra no; exact q.2.2 (iff_of_false u no)
    exact t.2.2 (iff_of_true (t.1.mpr (h (q.2.1.mp z))) (h z))
  · by_cases u : x ∈ D.side b
    · exact q.2.2 (iff_of_true (h u) (q.2.1.mpr (h (t.1.mp u))))
    have z : y ∈ D.side b := by by_contra no; exact t.2.2 (iff_of_false u no)
    exact q.2.2 (iff_of_true (q.1.mpr (h (t.2.1.mp z))) (h z))
  rw [disjoint_left] at h
  by_cases u : x ∈ D.side a
  · exact t.2.2 (iff_of_false (h u) (fun y => h (q.1.mp u) (t.2.1.mp y)))
  have z : y ∈ D.side a := by by_contra no; exact q.2.2 (iff_of_false u no)
  exact t.2.2 (iff_of_false (fun x => h (q.2.1.mp z) (t.1.mp x)) (h z))

theorem estimate (x y z w : Fin r) (q : ∀ a, ¬distinguishes (D.side a) x y z w) :
    D.dist x y + D.dist z w ≤ D.dist x z + D.dist y w := by
  simp only [Prices.edge,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have t := q i
  by_cases a : x ∈ D.side i <;> by_cases b : y ∈ D.side i <;>
    by_cases c : z ∈ D.side i <;> by_cases d : w ∈ D.side i <;>
    simp [distinguishes,a,b,c,d] at t ⊢

def diameter (D : Prices r e) (x y : Fin r) := D.price x + D.price y + D.dist x y

theorem comm (D : Prices r e) (x y : Fin r) : diameter D x y = diameter D y x := by
  unfold diameter
  rw [add_comm (D.price x),D.dist_comm]

theorem four (u : D.Nested) (x y z w : Fin r) :
    diameter D x y + diameter D z w ≤
      max (diameter D x z + diameter D y w) (diameter D x w + diameter D y z) := by
  by_cases h : ∀ i, ¬distinguishes (D.side i) x y z w
  · refine le_trans ?_ (le_max_left _ _)
    have := estimate _ _ _ _ h
    unfold diameter
    omega
  push Not at h
  obtain ⟨a,q⟩ := h
  refine le_trans ?_ (le_max_right _ _)
  have f := estimate _ _ _ _ (compatible u x y z w a q)
  rw [D.dist_comm w z] at f
  unfold diameter
  omega

end Range
end NR15.Root.High
