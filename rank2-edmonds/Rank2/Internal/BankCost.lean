import Rank2.Internal.BankArray
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Table construction includes initializing the tree and inserting
every result. No table access examines an entire previous version. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Bank

def fee (N : ℕ) := 12*N.size+4

theorem fee_pos (N : ℕ) : 0 < fee N := by unfold fee; omega

namespace Array
variable {A I : Type} [Fintype I]

theorem lay_work (f : I → Run A) (l : List I) :
    (lay f l).work = (l.map (fun i => (f i).work + (8*(Nat.card I).size+3))).sum +
      3*(Nat.card I).size := by
  induction l with
  | nil => simp [lay,Page.empty_cost]
  | cons i l ih =>
    simp [lay,Run.step,Page.set_cost,ih]
    omega

theorem lay_peak (f : I → Run A) {b : ℕ} (h : ∀ i, (f i).peak ≤ b) (l : List I) :
    (lay f l).peak ≤ b := by
  induction l with
  | nil => simp [lay,Page.empty_cost]
  | cons i l ih => simp [lay,Run.step,Page.set_cost,h i,ih]

theorem create_cost {N : ℕ} {f : I → Run A} {w : I → ℕ} {h : ℕ}
    (hs : Nat.card I ≤ N) (hw : ∀ i, (f i).work ≤ fee N * w i) (hh : ∀ i, (f i).peak ≤ h) :
    (create f).work ≤ fee N * ∑ i, (w i+2) ∧ (create f).peak ≤ h := by
  refine ⟨?_,lay_peak f hh _⟩
  change (lay f Finset.univ.toList).work ≤ _
  rw [lay_work,Finset.sum_map_toList,Finset.mul_sum]
  have hd := Nat.size_le_size hs
  have he : 3*(Nat.card I).size ≤ ∑ _ : I, 3*(Nat.card I).size := by
    rw [Finset.sum_const,Finset.card_univ,Nat.card_eq_fintype_card]
    change _ ≤ Fintype.card I * (3*(Fintype.card I).size)
    cases Fintype.card I with
    | zero => simp
    | succ k => rw [Nat.succ_mul k]; omega
  have hc := Nat.add_le_add_left he
    (∑ i, ((f i).work + (8*(Nat.card I).size+3)))
  apply hc.trans
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Nat.mul_add]
  have hh' := hw i
  have hd' : 8*(Nat.card I).size+3+3*(Nat.card I).size ≤ fee N * 2 := by
    unfold fee
    omega
  omega

end Array
end Rank2.Bank
