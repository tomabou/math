import NR53.EchoFixed
import NR53.EchoPredict
import NR53.Amortized

/-! Both the search for a nonzero denominator and the subsequent consistency check cost a single row pass each. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53.Front.EchoCheck
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {x : X → Data F} {w : X → Motion} {i j : X → ℕ} {z : X → MapData F}

/-! A persistent rectangular array is updated by overwriting single cells. Untouched columns, including all their exterior defaults, are preserved. -/
section
variable {m n : ℕ} {q : Mem ℕ} {G : Grid F} {f : ℕ → ℕ → F}

def stamped (m n : ℕ) (G : Grid F) := rectangle m n G = G

theorem stamp (m n : ℕ) (f : ℕ → ℕ → F) : stamped m n (rectangle m n f) := by
  funext r i
  simp only [rectangle,tab]
  split_ifs <;> simp [tab]; omega

theorem rect_eq {g : ℕ → ℕ → F} (same : ∀ j < m, ∀ i < n, f j i = g j i) :
    rectangle m n f = rectangle m n g := by
  funext j i
  by_cases a : j < m
  · by_cases b : i < n
    · exact (rectangle_in _ a b).trans ((same _ a _ b).trans (rectangle_in _ a b).symm)
    simp [rectangle,tab,a,b]
  simp [rectangle,tab,a]

end

end NR53.Front.EchoCheck
