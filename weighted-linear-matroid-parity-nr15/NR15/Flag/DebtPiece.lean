import NR15.Flag.DebtCharge

/-! Expose a finite family of intervals from a proof of the
deferred cost. Empty paths never have to meet a live copy. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Debt
open NR53 Finset
open scoped Classical
variable {A B C D i j k l m n o p r s t u v w : ℕ}
variable {X Y Z : Rule} {q : ℕ → ℕ}


structure Piece where
  start : ℕ
  count : ℕ
  toll : ℕ → ℕ

namespace Piece
variable {d : Piece}

def price (A B : ℕ) (d : Piece) := A + B*use d.start d.count d.toll
def spans (d : Piece) (i : ℕ) := i = d.start ∨ d.start ≤ i ∧ i < d.start+d.count
def sound (X : Rule) (d : Piece) := d.count = 0 ∨ Good X d.start d.count d.toll
def amount (d : Piece) (i : ℕ) :=
  if d.start ≤ i ∧ i < d.start + d.count then d.toll i else 0

theorem covered (h : d.start ≤ i ∧ i < d.start+d.count) :
    d.amount i = d.toll i := ite_eq_left h

theorem total (d : Piece) (n : ℕ) :
    ∑ i ∈ range n, d.amount i ≤ use d.start d.count d.toll := by
  let U := Ico d.start (d.start+d.count)
  have e : ∑ i ∈ U, d.toll i = use d.start d.count d.toll := by
    unfold use
    refine sum_bij' (fun i _ => i-d.start) (fun i _ => d.start+i) ?_ ?_ ?_ ?_ ?_
    · intro i u
      have := mem_Ico.mp u
      exact mem_range.mpr (by omega)
    · intro i u
      have := mem_range.mp u
      exact mem_Ico.mpr (by omega)
    · intro i u
      have := mem_Ico.mp u
      omega
    · intro i u
      omega
    intro i u
    congr 1
    have := mem_Ico.mp u
    omega
  rw [← e]
  have t : ∑ i ∈ range n, d.amount i = ∑ i ∈ (range n ∩ U), d.toll i := by
    rw [← filter_mem_eq_inter]
    unfold amount
    rw [sum_filter]
    simp [U]
  rw [t]
  exact sum_le_sum_of_subset inter_subset_right

end Piece
end NR15.Flag.Debt

