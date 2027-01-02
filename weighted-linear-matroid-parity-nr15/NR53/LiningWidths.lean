import NR53.LiningMove

/-! Relate the physical number of axes counted in each cell to the widths used by the charging proof. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Skew Skew.Hubs Wedge Phys Phys.Bands
variable {F : Type} [Field F] {n t : ℕ} {base : Mem ℕ} {pivot : Bool}
  {p q : Fin n → ℤ} {h f : Fin n → Pile F} {i j k : Fin n} {L : Set (Fin n)}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  [DecidableEq F] {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) (v : Look w.peel.hubs (hopBack x) w.peel.parts)
include w

omit w in
theorem count_width (f : Fin n → Fin n) (i : Fin n) :
    {j | f j = f i}.ncard = widthAt f i := by
  rw [Set.ncard_eq_toFinset_card,widthAt]
  congr 1
  ext j
  simp

theorem group_count (i : Fin n) : (w.groupOf i).ncard = widthAt w.guide.stage.pin i := by
  have e : w.groupOf i = {j | w.guide.stage.pin j = w.guide.stage.pin i} :=
    Set.ext fun _ => Subtype.ext_iff
  rw [e,count_width]

theorem split_count (i : Fin n) : (w.splitOf i).ncard = widthAt w.peel.pin i :=
  count_width _ _

theorem major_count (m : w.major i) : (w.groupOf i).ncard < 2*(w.splitOf i).ncard := by
  rw [w.group_count,w.split_count];exact m

end NR53.Front.Look
