import NR53.ColdCredit

/-! Equality of the cold accounts excludes any opening, including a
unary one. The state of a surviving cold part can then be read at its
unchanged pivot. -/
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

section

include w
open Stages
open Phys.Roll Phys.Reader.Collect

include v

theorem sealed_parts (e : ∀ i, v.due i = w.due i) (k) : ¬w.opening k := by
  intro h
  have g : w.opening (w.parts.ofAxis (w.parts.hub k)) := by rw [w.parts.own];exact h
  have b : w.guide.stage.pin (w.parts.hub k) = w.parts.hub k := k.property
  exact (w.due_strict v _ g b).ne (e _)

theorem cold_equal (e : ∀ i, v.due i = w.due i) (i) (l : v.guide.stage.level i < 2) :
    v.guide.stage.Same w.guide.stage i := by
  obtain ⟨p,d⟩ := w.settled v i (w.sealed_parts v e _) l
  refine ⟨p,le_antisymm ?_ d⟩
  by_contra! q
  have z : w.guide.stage.level i = 0 := by omega
  have y : v.guide.stage.level i = 1 := by omega
  let j := w.guide.stage.pin i
  have r : w.guide.stage.pin j = j := w.guide.stage.fixed i
  have s : v.guide.stage.pin j = j := by
    unfold j
    rw [← p,v.guide.stage.fixed]
  have a : w.guide.stage.level j = 0 := (w.guide.stage.common i).trans z
  have b : v.guide.stage.level j = 1 := by
    unfold j;rw [← p,v.guide.stage.common,y]
  have u := e j
  simp [due,a,b,r,s] at u
  omega

end

end Look

end NR53.Front
