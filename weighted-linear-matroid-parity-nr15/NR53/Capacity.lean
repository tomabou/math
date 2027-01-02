import NR53.DualTest

/-! Perturb just the required axes in Q. Each needed crossing is made
one shorter, leaving the lower bound valid. This proves the cut and
site capacities at once, including a tree with no live edges. -/
set_option autoImplicit false
namespace NR53.Cleared
open Finset Locations
variable {F : Type} [Field F] {r p e v : ℕ} {A : Mat F r p} {D : Prices r e}
  {B Z : Selection p} {w : Fin p → ℤ} {P Q : Selection r} {E : Selection e}
  {G : Locations r e v}

theorem capacity (h : Cleared A w D B P Z) (sub : Q ⊆ P) (live : E ⊆ D.live)
    (cuts : ∀ x ∈ Q, ∀ y, ¬ D.same x y → ∃ i ∈ E, sep D x y i) :
    Q.card ≤ E.card := by
  have test : Weak A w (D.test Q E) := by
    refine ⟨Prices.test_odd h.weak.odd _ _,?_⟩
    intro i x y nz
    have price := h.weak.localBound i x y nz
    have dist := D.test_mono Q E x y
    have same := h.one i x y nz
    change D.price x + ind Q x + (D.price y + ind Q y) + (D.test Q E).dist x y ≤ _
    by_cases a : x ∈ Q ∨ y ∈ Q
    · have zi : i ∈ Z := by
        by_contra no
        simp only [ind,ite_eq_right no] at same
        rcases a with a|a
        · rw [ite_eq_left (sub a)] at same; omega
        · rw [ite_eq_left (sub a)] at same; omega
      have le : ind Q x + ind Q y ≤ 1 := by
        simp only [ind,ite_eq_left zi] at same
        unfold ind
        have u : x ∈ Q → x ∈ P := fun z => sub z
        have t : y ∈ Q → y ∈ P := fun z => sub z
        split_ifs at same ⊢ <;> first | omega | tauto
      by_cases eq : D.same x y
      · have z : D.dist x y = 0 := by
          rw [Prices.edge]
          apply sum_eq_zero
          intro j _
          by_cases b : D.len j = 0
          · simp [b]
          · rw [ite_eq_left (eq j b)]
        have l := h.strict i zi x y nz eq
        omega
      · have c : ∃ j ∈ E, sep D x y j := by
          rcases a with a|a
          · exact cuts x a y eq
          · obtain ⟨j,hj,t⟩ := cuts y a x (fun b => eq (fun l hl => (b l hl).symm))
            exact ⟨j,hj,fun b => t b.symm⟩
        obtain ⟨j,hj,t⟩ := c
        have lt := Prices.test_strict Q live hj t
        omega
    · rw [not_or] at a
      simp only [ind,ite_eq_right a.1,ite_eq_right a.2]
      omega
  have l := test.bound h.basis
  rw [Prices.test_lower Q live,h.exactCost] at l
  omega

theorem edges (h : Cleared A w D B P Z) : P.card ≤ D.live.card := by
  apply h.capacity (Subset.refl _) (Subset.refl _)
  intro x _ y ne
  by_contra! no
  apply ne
  intro i hi
  exact not_not.mp (no i (Prices.mem_live.mpr (Nat.pos_of_ne_zero hi)))

theorem local_capacity (h : Cleared A w D B P Z) (g : G.Fits D) (k : Fin v) :
    (G.nodes P).load k ≤ (G.nodes univ).deg k := by
  apply h.capacity (piece_sub (s := P) (c := G.site) (k := k))
    (show G.star k ⊆ D.live from fun i hi => Prices.mem_live.mpr (g.positive k i hi))
  intro x hx y ne
  rw [← (mem_piece.mp hx).2]
  exact g.separate x y (fun t => ne (g.same x y t))

end NR53.Cleared
