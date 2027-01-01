import FastLDMI.BranchCosts.Columns

/-! The short-circuit test may read the installed integer cell directly on every visited row. -/

namespace FastLDMI.BranchCosts
open LDMI Arms Arms.Dag Audit.Sites

variable {V K : Type} [DecidableEq V]

variable (M T : Mask V) (bit : V → Bool) (u : V → V)

def locate (pivot : V) (word : V → ℤ) (r : ℕ) : List V → Measured Bool
  | [] => ⟨false,steps [.read,.jump,.write]⟩
  | i::l =>
    let j := u i
    let g := both (both (both (both (both (probe M i) (check [.read,.jump] (bit i)))
      (probe M j)) (invert (probe T j))) (check [.jump] (decide (i ≠ pivot))))
      (check [.read,.jump] (decide (word i = r)))
    pre [.read,.jump,.read,.read,.read]
      (g (fun _ => ⟨true,steps [.write]⟩) (fun _ => locate pivot word r l))

theorem locate_eq (o : TJ.Extended.Reply V K) (word : V → ℤ) (r : ℕ)
    (xs : List V) (v : ∀ i ∈ xs, word i = column (o.label i)) :
    locate M T bit u o.pivot word r xs = seek M T bit u o r xs := by
  induction xs with
  | nil => rfl
  | cons i l ih =>
    rw [locate,seek]
    simp only [v i (.head _),ih fun j h => v j (.tail _ h),rowTest]

/-- The caller's mask is `M`. The child uses `C` to initialize its pins.
The old integer cells are arbitrary and only the child's own rows are cleared. -/
theorem installed_seek [Field K] [DecidableEq K] (C : Mask V) (A : Arms.Site V K)
    (xs : List V) (E : TF.Engine V K) (omitCol : ℕ → Bool) (old : V → ℤ) (r : ℕ) :
    let y := sleeve C bit u xs (TJ.Coat.skip omitCol) E
    let z := install C bit u A xs y old
    let o := (finishKeys C bit u A xs E omitCol).result
    z.time = (installPins C bit u A xs y).time ∧
    refines (locate M T bit u o.pivot z.result.label r xs) (strike M T bit u o r xs) := by
  let y := sleeve C bit u xs (TJ.Coat.skip omitCol) E
  let o := (finishKeys C bit u A xs E omitCol).result
  obtain ⟨h,e⟩ := install_ok C bit u A xs y old
  refine ⟨e,?_⟩
  rw [locate_eq M T bit u o _ _ xs h.2.2]
  exact seek_refines ..

end FastLDMI.BranchCosts
