import NR53.RectPin
import NR53.RowGauge
import NR53.CountTies

/-! Use the pivot rule at the next view of an enduring hot group.
Openings from different groups do not change its members. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
namespace Look
variable (w : Look R x P)
variable (v : Look w.peel.hubs (hopBack x) w.peel.parts)
include w
open Stages
open Phys Phys.Bands Packing

include v
theorem link (b : Ordered n x) (i : Fin n) (l : w.guide.stage.level i = 2)
    (big : 3 ≤ (w.guide.stage.groupAt i).card)
    (same : w.guide.stage.marks w.dye i = v.guide.stage.marks w.dye i) :
    w.guide.stage.pin i = v.guide.stage.pin i ∨
      w.dye (w.guide.stage.pin i) = true ∧ w.dye (v.guide.stage.pin i) = false := by
  have inside (j) (e : j ∈ w.guide.stage.groupAt i) :
      w.peel.hubs.ofAxis j = w.peel.hubs.ofAxis i := by
    apply (home_iff w.peel.hubs j i).mp
    change w.reveals.children.pin j = w.reveals.children.pin i
    rw [(w.stays _ ((Stage.group_same e).trans l)).1,(w.stays _ l).1]
    exact w.guide.stage.member.mp e
  have many : w.peel.hubs.Broad (w.peel.hubs.ofAxis i) := by
    by_contra d
    obtain ⟨a,_,_,e⟩ := one_tip d
    let r := Wedge.home w.peel.hubs i
    have sub : w.guide.stage.groupAt i ⊆ {a,r} := by
      intro j h
      exact mem_insert.mpr (or_iff_not_imp_right.mpr fun ne =>
        e j (inside j h) (fun x => ne (mem_singleton.mpr x)))
    have h := (card_le_card sub).trans (card_insert_le a {r})
    rw [card_singleton] at h
    omega
  have q := v.retain (b.hop w) i (w.grows v i l) ⟨many.two⟩ (fun j y m => inside j
    (by
      have z : j ∈ w.guide.stage.marks w.dye i := by rw [same]; exact mem_filter.mpr ⟨y,m⟩
      exact (mem_filter.mp z).1))
  have a : w.guide.stage.pin i = Wedge.home w.peel.hubs i := (w.stays _ l).1.symm
  rw [a]
  exact q

end Look
end NR53.Front
