import BDShift

/-!
# Specification of a trial center

The option is the explicit singularity flag. The numerical implementation
of the same function is given in ModelProbe.
-/
noncomputable section
set_option autoImplicit false
namespace BoundedRank
open scoped Classical

variable {d n : ℕ} {F : Type} [Field F]
  {D D' : Data d n F} {z : Point n F}

def probe (D : Data d n F) (z : Point n F) : Option (Data d n F) :=
  if Reg D z then some (change D z) else none

theorem probe_eq_some : probe D z = some D' ↔ Reg D z ∧ change D z = D' := by
  unfold probe
  split <;> simp_all

theorem probe_eq_none : probe D z = none ↔ ¬Reg D z := by
  simp [probe]

end BoundedRank
