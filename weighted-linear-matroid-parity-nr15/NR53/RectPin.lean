import NR53.BandsWalk
import NR53.LookRank

/-! If an existing hot part is broad and no new row enters, the
selection policy allows just one direction of change. -/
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

def dye (_w : Look R x P) := side (small n x.1.1.1.1.1.2)

theorem retain (b : Ordered n x) (i : Fin n)
    (l : w.guide.stage.level i = 2) (big : (startHubs R x.1.1).Broad (R.ofAxis i))
    (old : ∀ j, j ∈ w.guide.stage.groupAt i → w.dye j = true → R.ofAxis j = R.ofAxis i) :
    Wedge.home R i = w.guide.stage.pin i ∨
      w.dye (Wedge.home R i) = true ∧ w.dye (w.guide.stage.pin i) = false := by
  let _ : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨R.hub k,R.own k⟩)
  have y : Phys.Bands.Forest (startHubs R x.1.1) (piles n x) w.dye :=
    (Bands.neat w.state.root.data).mp b
  have g := w.state.root.lit
  have a : Sticky w.guide (litData x.1.1).1.2 := guided_sticky g w.view
  have d (i) : w.dye i = true ↔ i.val < (litData x.1.1).1.2 :=
    by
      simp [dye,side,small,litData]
      rfl
  have m : (startHubs R x.1.1).NoInside (trimmed D x.1.1.1.2).B := by
    intro i j r
    have u := w.state.clean i j r
    simp [trimmed,tightMatrix,matrix_at,u]
  have e := a.retain (a₀:=w.guide.toHead i) y.exactSize.slim d g.color g.mono m
      ((w.guide.hot _).mp ((w.guide.stage.common i).trans l))
      (Guide.into.mp rfl) big (fun j f t => old j
        (w.guide.stage.member.mpr (congrArg Subtype.val (Guide.into.mpr f))) t)
  exact e.imp Eq.symm id

end Look
end NR53.Front
