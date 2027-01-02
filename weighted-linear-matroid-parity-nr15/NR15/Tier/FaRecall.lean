import NR53.WideLabUpperWaveReady
import NR53.WideLabUpperSupport

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Skew Branched

variable {F : Type} [Field F] {n : ℕ}

/-- A shared table contains one cross-block value per pair of coordinates,
at the first slot where the two coordinates meet. The top form uses the
same convention, with the count as sentinel. -/
def recall (root : Fin n → Fin n) (old : Replace.Packet F) (bits : Fin n → Bool)
    (T : Grid F) (k : ℕ) (L : Set (Fin n)) (A : Form F (Fin n → F)) :=
  ∀ i ∈ L, bits i = true → ∀ j ∈ L, bits j = false → root i ≠ root j →
    (∀ t < k, ¬ ((orderTag n old).zone t i ∧ (orderTag n old).zone t j)) →
    T i.val j.val = A.val (Skew.axis F i) (Skew.axis F j)

end NR53.Wedge.Spin.Deferred.Nested

