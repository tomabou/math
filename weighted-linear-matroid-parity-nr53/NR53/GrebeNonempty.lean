import NR53.GrebeEmpty
import NR53.RecoverShot

/-! A genuinely nonzero direction always certifies a positive number of ordinary pair identifiers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Recover
open Matrix Finset Module Skew
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {P : FamilyOut F I} {p s : I → ℤ} {j : I} {L : Set I}
  {d : F} {z v : I → F} {w b : ℤ} {x : Ext F (I → F)}

variable {D : Type} [DecidableEq D] {A : Tagged F I D}
    {Q : H → Tagged F I D} {S : Set H} {J : Finset D} {y : Ext F (I → F)}

theorem Graded.ids_nonempty (u : Graded (A J) p s j L w b d v)
    (r : UnitAtEmpty A) (z : v ≠ 0) : J.Nonempty := by
  by_contra e
  rw [not_nonempty_iff_eq_empty.mp e] at u
  obtain ⟨x,c,n,h⟩ := u.actual
  have vj : v j = 0 := by
    by_contra q
    exact (u.support j q).2.1 rfl
  have a := congrArg (response (coord F j)) (r h)
  rw [map_smul,direction vj] at a
  have b : response (coord F j) 1 = 0 := by simp [response]
  rw [b] at a
  exact z ((smul_eq_zero.mp a).resolve_left n)

end NR53.Wedge.Recover
