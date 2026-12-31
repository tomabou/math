import NR53.RecoverFees
import NR53.RecoverTags
import NR53.BranchSpan

/-! A physical return with no selected ordinary pair has unit leading term through every mounting operation. -/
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

def UnitAtEmpty (A : Tagged F I D) : Prop :=
  ∀ {w b x y}, A ∅ w b x y → y = 1

theorem ordinary_unit (p s : I → ℤ) (j : I) (L : Set I) (i : D) :
    UnitAtEmpty (ordinary F p s j L i) := by
  rintro _ _ _ _ (⟨_,_,_,_,v⟩|⟨e,_⟩)
  · exact v
  · simp at e

theorem Use.unit_empty (u : Use Q S J w b x y) (h : J = ∅)
    (t : ∀ i ∈ S, UnitAtEmpty (Q i)) : y = 1 := by
  induction u with
  | empty => rfl
  | @take S k w b u d x y z v J K a e _ ih =>
    obtain ⟨rfl,rfl⟩ := union_eq_empty.mp h
    rw [t k a e,ih rfl (fun i q => t i q.1),one_mul]

variable [Fintype U] {G : Family F I U} {R : Hubs G H} {E : R.Resolution} {k : H}
  {f : I → F} {B : Form F (I → F)}
end NR53.Wedge.Recover
