import NR53.Project

/-! Deletion and contraction for one original pair ID. This simultaneously
detects dependence of its two legs and gives the residual matrix. -/
set_option autoImplicit false
namespace NR53
open Finset
variable {F : Type} [Field F] [DecidableEq F] {p m : ℕ}

def Before (m : ℕ) (J : Selection p) := ∀ i ∈ J, i.val < m

namespace Pivot

def addLeg (e : Fin p) (J : Selection p) :
    Option (Option (↥J × Bool)) → (↥(insert e J) × Bool)
  | none => (⟨e,mem_insert_self ..⟩,false)
  | some none => (⟨e,mem_insert_self ..⟩,true)
  | some (some (i,b)) => (⟨i.val,mem_insert_of_mem i.property⟩,b)

theorem bijective_addLeg {e : Fin p} {J : Selection p} (h : e ∉ J) :
    Function.Bijective (addLeg e J) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · have ne (i : ↥J) : i.val ≠ e := fun u => h (u ▸ i.property)
    have en (i : ↥J) : e ≠ i.val := (ne i).symm
    rintro (_|(_|⟨i,b⟩)) (_|(_|⟨j,c⟩)) <;>
      simp [addLeg,ne,en]
  · simp only [Fintype.card_option,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,
      Finset.card_insert_of_notMem h]
    omega

def leg1 (r m : ℕ) (X : Grid F) :=
  drop r (2*(m+1)) (2*m) X

def possible (r m : ℕ) (X : Grid F) : Bool :=
  if row r (2*m) X < r then decide (row r (2*m+1) (leg1 r m X) < r) else false

def contract (r m : ℕ) (X : Grid F) :=
  drop r (2*(m+1)) (2*m+1) (leg1 r m X)

theorem contract_iff (r : ℕ) (X : Grid F) (e : Fin p) {J : Selection p} (h : Before e.val J) :
    Free (asMat r p X) (insert e J) ↔ possible r e.val X = true ∧
      Free (asMat r p (contract r e.val X)) J := by
  have he : e ∉ J := fun he => (Nat.lt_irrefl _) (h e he)
  let f := Equiv.ofBijective (addLeg e J) (bijective_addLeg he)
  let j := prepend (2*e.val+1) (cols J)
  have link : (selected (asMat r p X) (insert e J)).col ∘ f =
      family r X (prepend (2*e.val) j) := by
    funext u
    rcases u with (_|(_|⟨i,b⟩)) <;> rfl
  have hj (u : ↥J × Bool) : cols J u < 2*(e.val+1) := by
    have := h u.1.val u.1.property
    unfold cols leg; split <;> omega
  have h' : ∀ i, j i < 2*(e.val+1) := by
    rintro (_|u)
    · change 2*e.val+1 < _; omega
    · exact hj u
  rw [free_iff,free_iff,← linearIndependent_equiv f,link,drop_iff r _ _ _ _ h',
    drop_iff r _ _ _ _ hj]
  change (_ ∧ _ ∧ _) ↔ _ ∧ LinearIndependent F (family r (contract r e.val X) (cols J))
  simp [possible,contract,leg1,and_assoc]
  intro _ _
  exact decide_eq_true_iff.symm

end Pivot
end NR53
