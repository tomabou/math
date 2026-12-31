import NR53.BranchZoneStatic
import NR53.ChangeLookActive
import NR53.ChangeLookPassive
import NR53.PulseLevel

/-! Shortening classes which meet the row side can be updated by intervals, leaving only one pivot per class. -/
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
open Phys.BranchOrder
variable {x₀ : Cabinet F} {m d s : ℕ}
open Classical Stages
open Phys.Reader.Collect
include w

def hasRow (m : ℕ) (i : Fin n) := ∃ j ∈ w.groupOf i, j.val < m

def moving (m : ℕ) (i : Fin n) := w.guide.stage.level i = 1 ∧ w.hasRow m i
def tone (m : ℕ) (i : Fin n) : ℤ := if w.moving m i then 1 else 0
def fixedRows (m : ℕ) := (small n m).image w.guide.stage.pin

theorem group_eq (e : j ∈ w.groupOf i) : w.groupOf j = w.groupOf i := by
  change w.parts.ofAxis j = w.parts.ofAxis i at e
  unfold groupOf
  rw [e]

theorem cold_pair (a : Bands.Ordered n x) (b : x.1.1.1.1.1.2 = m)
    (u : w.guide.stage.level i ≠ 2) (z : ¬w.hasRow m i) :
    ∃ r s, ∀ j ∈ w.groupOf i, j = r ∨ j = s := by
  have h := a i
  simp only [(printed w.state.root.data).1,home_iff] at h
  have t : binary (side (small n m)) (w.groupOf i) := by
    rw [(w.group_old u).1,← b]
    cases h <;> assumption
  apply t
  intro j e
  have g : ¬ j.val < m := fun l => z ⟨j,e,l⟩
  simp [side,small,g]

theorem rows_card (m : ℕ) : (w.fixedRows m).card ≤ m := by
  apply card_image_le.trans
  have q : (small n m).image Fin.val ⊆ range m :=
    fun r y => by
      obtain ⟨i,l,rfl⟩ := mem_image.mp y
      exact mem_range.mpr (mem_filter.mp l).2
  have z := card_le_card q
  rwa [card_image_of_injective _ Fin.val_injective,card_range] at z

theorem pin_paid (a : w.hasRow m i) (t : w.guide.stage.pin i = i) :
    i ∈ w.fixedRows m := by
  obtain ⟨j,e,h⟩ := a
  exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,(congrArg Subtype.val e).trans t⟩

theorem cold_rate (u : w.guide.stage.level i ≠ 2) (r : i ∉ w.fixedRows m)
    (g : w.guide.velocity i ≠ w.tone m i) :
    w.guide.stage.level i = 1 ∧ ¬w.hasRow m i := by
  rw [w.guide.speed,tone,moving] at g
  have q := w.guide.stage.max i
  by_cases h : w.guide.stage.level i = 1
  · refine ⟨h,fun e => ?_⟩
    have b : w.guide.stage.pin i ≠ i := fun f => r (w.pin_paid e f)
    simp [h,e,b] at g
  have k : w.guide.stage.level i = 0 := by omega
  simp [k] at g

end NR53.Front.Look
