import GMP.Panels.DivideGrade

namespace GMP.Panels.Subdivision

open Finset Sum Matrix Equiv UMP.Augment

variable {X I C : Type} [DecidableEq X] [DecidableEq I] [Fintype X] [Fintype I]
  {A : Matrix X X Bit} {m : X → X} {b : X → Prop} {s : Finset I} {σ : Perm I}

private theorem two_lines (p q r s : Bit) :
    p*s = q*r → (p = 0 ∧ q = 0) ∨ (r = 0 ∧ s = 0) ∨ (p = r ∧ q = s) := by
  revert p q r s
  decide

theorem cross {x y u v : X} (reg : A.det ≠ 0) (ne : x ≠ y)
    (sparse : ∀ i, i ≠ u → i ≠ v → A x i = 0 ∧ A y i = 0) :
    UMP.Root.Cross (A x) (A y) u v := by
  intro eq
  rcases two_lines _ _ _ _ eq with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · apply reg
    apply det_eq_zero_of_row_eq_zero x
    intro i
    by_cases e : i = u
    · exact e.symm ▸ a
    by_cases f : i = v
    · exact f.symm ▸ b
    exact (sparse _ e f).1
  · apply reg
    apply det_eq_zero_of_row_eq_zero y
    intro i
    by_cases e : i = u
    · exact e.symm ▸ a
    by_cases f : i = v
    · exact f.symm ▸ b
    exact (sparse _ e f).2
  apply reg
  apply det_zero_of_row_eq ne
  funext i
  by_cases e : i = u
  · exact e.symm ▸ a
  by_cases f : i = v
  · exact f.symm ▸ b
  exact (sparse _ e f).1.trans (sparse _ e f).2.symm

omit [DecidableEq X] in
theorem two_members {L : X → ℕ} {x y z : X} {j : ℕ}
    (card : (layer L j).card = 2) (f : L x = j) (g : L y = j)
    (ne : x ≠ y) (hit : L z = j) : z = x ∨ z = y := by
  classical
  have sub : ({x,y} : Finset X) ⊆ layer L j :=
    insert_subset (layer_iff.mpr f) (singleton_subset_iff.mpr (layer_iff.mpr g))
  have eq : ({x,y} : Finset X) = layer L j :=
    eq_of_subset_of_card_le sub (by simp [card,ne])
  have mem := layer_iff.mpr hit
  rwa [←eq,mem_insert,mem_singleton] at mem

theorem contact {x y u v : X} {L : X → ℕ} {a c k : ℕ}
    (reg : A.det ≠ 0) (grade : ∀ x y, A x y ≠ 0 → L x + L y = 2*k+1)
    (card : (layer L a).card = 2) (total : c+a = 2*k+1)
    (l : L x = c) (r : L y = c) (ne : x ≠ y)
    (p : L u = a) (q : L v = a) (diff : u ≠ v) :
    UMP.Root.Cross (A x) (A y) u v := by
  apply cross reg ne
  intro i h j
  have off : L i ≠ a := fun e => (two_members card p q diff e).elim h j
  exact ⟨of_not_not fun nz => by have := grade _ _ nz; omega,
    of_not_not fun nz => by have := grade _ _ nz; omega⟩

end GMP.Panels.Subdivision

