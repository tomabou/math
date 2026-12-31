import NR53.Book

/-! The test support need not contain all axes of its side. A scalar scan determines the opposite side from any one nonzero entry, and an address beyond the physical dimension gives a zero gate contact. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute Substitute.Pool NR53.Recovery.Labels
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {δ : ℝ}
open Force
namespace Book
variable {a : Argument F} {r : Panel.Reply} {P : Page F}

def unilateral (a : Argument F) (b : Bool) :=
  (∃ i < size a, a.2 i ≠ 0) ∧ ∀ i < size a, a.2 i ≠ 0 → (sheet a).row i = !b

theorem unilateral.row {b : Bool} (h : unilateral a b) : testRow a = b := by
  obtain ⟨i,t,r⟩ := h.1
  have o : anchor a < size a :=
    (largest_bound (fun j => !decide (a.2 j = 0)) (fun _ => 0) _).elim id
      (fun y => y.trans_lt (Nat.zero_lt_of_lt t))
  have l : a.2 (anchor a) ≠ 0 := by
    simpa [anchor] using
      (largest_spec (fun j => !decide (a.2 j = 0)) (fun _ => 0) _ _ t (by simp [r])).1
  rw [testRow,h.2 _ o l,Bool.not_not]

theorem same (e : root a = false) (i j : ℕ) (r : i < (input a).c+(input a).a)
    (s : 0 < i) (u : 0 < j) : (heavy a).data i j = (input a).data i j := by
  change insert a (testRow a) i j = _
  rw [insert,ite_eq_right (by simp [e] : ¬ root a = true)]
  split
  · rw [withRow,store_other _ _ (ne_of_gt s)]
  rw [withCol,tab_in _ _ r,store_other _ _ (ne_of_gt u)]

theorem inserted_row (e : root a = false) (t : testRow a = true)
    {j : ℕ} (h : j < (input a).d+(input a).b) :
    (heavy a).data 0 j = read a (colAt a j) := by
  change insert a (testRow a) 0 j = _
  simp only [insert,e,Bool.false_eq_true,ite_false,t,ite_true,withRow,store_same]
  rw [tab_in _ _ h]

theorem inserted_col (e : root a = false) (t : testRow a = false)
    {i : ℕ} (h : i < (input a).c+(input a).a) :
    (heavy a).data i 0 = -read a (rowAt a i) := by
  change insert a (testRow a) i 0 = _
  simp only [insert,e,Bool.false_eq_true,ite_false,t,withCol]
  rw [tab_in _ _ h,store_same,zero_sub]

theorem on_root (e : root a = true) : (heavy a).data = (input a).data :=
  ite_eq_left e

end Book
end NR53.Recovery
