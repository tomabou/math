import NR53.Cubic

/-! A fifth root selected by an index scan. Both the comparisons and the fixed exponent are paid. -/
set_option autoImplicit false
namespace NR53.Ordinary.Route.Fifth
variable {I : Type*} {T : I → ℝ}

def root (m : ℕ) :=
  scan 0 (fun j k => if m < (j+1)^5 then k else j+1) m

theorem root_iff {n m : ℕ} : n ≤ root m ↔ n^5 ≤ m := by
  let f := fun (j k : ℕ) => if m < (j+1)^5 then k else j+1
  have eq (t : ℕ) : n ≤ scan 0 f t ↔ n ≤ t ∧ n^5 ≤ m := by
    induction t with
    | zero =>
      simp only [scan]
      exact ⟨fun h => ⟨h,by rw [show n = 0 by omega];simp⟩,And.left⟩
    | succ t ih =>
      rw [scan]
      unfold f at *
      split
      next h =>
        rw [ih]
        exact ⟨fun s => ⟨by omega,s.2⟩,fun s =>
          ⟨by by_contra! l;exact h.not_ge ((Nat.pow_le_pow_left l _).trans s.2),s.2⟩⟩
      next h =>
        exact ⟨fun s => ⟨s,(Nat.pow_le_pow_left s _).trans (le_of_not_gt h)⟩,And.left⟩
  exact (eq m).trans ⟨And.right,fun h => ⟨(Nat.le_self_pow (by decide) n).trans h,h⟩⟩

theorem root_le (m : ℕ) : root m ^ 5 ≤ m := root_iff.mp le_rfl

end NR53.Ordinary.Route.Fifth
