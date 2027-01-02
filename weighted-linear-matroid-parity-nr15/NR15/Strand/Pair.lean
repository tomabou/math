import NR15.Strand.Paths

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Strand

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Middle NR53.Wedge NR15.Ridge Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n t d k H : ℕ} {root a : Fin n → Fin n}
  {h : Fin n → Pile F} {i j l m : Fin n} {L : Set (Fin n)}
  {K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {u : Fin n → Fin n → F} {p : Fin n → ℤ} {χ : Fin n → Bool}
  {c c' : Deck F n} {f : Set (Fin n) → ℕ} {P : Mouth.Scale}

theorem binary (r : Binary root) (e : ∀ j ∈ L, root i = root j) :
    #L.toFinset ≤ 2 := by
  by_cases y : ∃ j ∈ L, j ≠ i
  · obtain ⟨j,u,v⟩ := y
    have w : L.toFinset ⊆ ({i,j} : Finset (Fin n)) := by
      intro k q
      rw [mem_insert,mem_singleton]
      by_cases g : k = i
      · exact Or.inl g
      exact Or.inr (r k i j (e k (Set.mem_toFinset.mp q)).symm (e j u).symm g v)
    exact (card_le_card w).trans (by simpa using card_insert_le i ({j} : Finset (Fin n)))
  have w : L.toFinset ⊆ ({i} : Finset (Fin n)) := by
    intro k q
    exact mem_singleton.mpr (by_contra fun g => y ⟨_,Set.mem_toFinset.mp q,g⟩)
  exact (card_le_card w).trans (by simp)

def Enough (P : Mouth.Scale) := 2*P.1.1+4*P.1.2 ≤ P.2.2

theorem small (w : Enough P) (e : #L.toFinset ≤ 2) : Mouth.mass P L ≤ P.2.2 := by
  rw [Mouth.measure]
  have b := Nat.mul_le_mul_left P.1.1 ((card_filter_le L.toFinset
    (fun j => j.val < P.2.1)).trans e)
  have d := Nat.mul_le_mul_left (2*P.1.2) e
  unfold Enough at w
  omega


end NR15.Strand
