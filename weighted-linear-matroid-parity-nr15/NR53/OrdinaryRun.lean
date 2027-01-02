import NR53.Toggle

/-! A deterministic ordinary solver, for arbitrary starting completed
bases. This construction chooses an inclusion-minimal augmentation.
It does not use the amortization for shortest augmentations. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset
variable {F : Type} [Field F] [DecidableEq F] {x : State F}

def Best (x : State F) := ∀ K, Free x.1.matrix K → K.card ≤ (x.1.decode x.2.1).card

end NR53.Ordinary
