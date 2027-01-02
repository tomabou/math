import NR53.UseGather
import NR53.RootMinor
import NR53.RecoverFees

/-! Validity of a returned mask with fixed singletons, before erasing either the pair IDs or the price. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge.Recover
open Matrix Finset Module Skew
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {P : FamilyOut F I} {p s : I → ℤ} {j : I} {L : Set I}
  {d : F} {z v : I → F} {w b : ℤ} {x : Ext F (I → F)}

variable {D : Type} [DecidableEq D] {A : Tagged F I D}
    {Q : H → Tagged F I D} {S : Set H} {J : Finset D} {y : Ext F (I → F)}
variable {G : Type} {T : Set H} {K : Finset D} {u e : ℤ} {a c : Ext F (I → F)}
  {f : H → G} {Y : Set G}
variable {B : Form F (I → F)} {Z : Finset I}

def Pays (Q : H → Tagged F I D) (S : Set H) (J : Finset D) (B : Form F (I → F))
    (Z : Finset I) (w : ℤ) :=
  ∃ x, Raw (Use Q S J) w x ∧ vac (B.C (fixedAxes F Z * x)) ≠ 0

end NR53.Wedge.Recover
