import NR53.InitLabPeriodArranged
import NR53.RectPin

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Phys Phys.Bands Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Packing
variable {F : Type} [Field F] {n : ℕ} {γ : Fin n → Bool} {μ : Fin n → ℕ}
  {p s : Fin n → ℤ} {h h' : Fin n → Pile F} {i j : Fin n}
  {L : Set (Fin n)}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {o : H → Prop}

section
variable [Fintype U] [DecidableEq F] {x y : Cabinet F}

def Layered (n : ℕ) (x : Cabinet F) :=
  ∀ i : Fin n, Tier 0 (side (small n x.1.1.1.1.1.2)) (piles n x)
    {j | currentPin n x j = currentPin n x i} (currentPin n x i)


theorem layered_iff (a : InputOK R x.1.1.1.1) :
    Layered n x ↔ RegionTrees 0 R (piles n x) (side (small n x.1.1.1.1.1.2)) := by
  have e (i : Fin n) : {j | currentPin n x j = currentPin n x i} =
      {j | R.ofAxis j = R.ofAxis i} := by
    ext j
    rw [(printed a).1]
    exact home_iff R j i
  simp only [Layered,e]
  rw [(printed a).1]
  unfold Wedge.home
  exact ⟨fun v k => by simpa only [R.own] using v (R.hub k),fun v i => v _⟩

theorem Layered.root (b : Layered n x) (w : Look R x P) :
    RegionTrees 0 w.parts w.stored (side (small n x.1.1.1.1.1.2)) := by
  let _ : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨R.hub k,R.own k⟩)
  have d := w.state.root.data
  have v : RegionTrees 0 (startHubs R x.1.1) (piles n x) (side (small n (litData x.1.1).1.2)) :=
    (layered_iff d).mp b
  have g := w.state.root.lit
  have a : Sticky w.guide (litData x.1.1).1.2 := guided_sticky g w.view
  have l (i) : side (small n (litData x.1.1).1.2) i = true ↔ i.val < (litData x.1.1).1.2 :=
    by simp [side,small]
  have m : (startHubs R x.1.1).NoInside (Front.trimmed D x.1.1.1.2).B := by
    intro i j r
    have u := w.state.clean i j r
    simp [Front.trimmed,tightMatrix,matrix_at,u]
  exact v.keep w.guide x.1.1.1.1 a l g.color g.mono m g.color D.form D.c

theorem Layered.hop (b : Layered n x) (w : Look R x P) : Layered n (hopBack x) := by
  have q := b.root w
  apply (layered_iff w.next.root.data).mpr
  rw [StepView.newpile w]
  exact q.release w.peel

theorem Layered.walk (b : Layered n x) (u : Walk R x P y) : Layered n y := by
  induction u with
  | stop => exact b
  | step w _ ih => exact ih (b.hop w)

end

end NR53.Branched.Rescan.Period
end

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
open Branched.Rescan.Period
namespace Look
variable (w : Look R x P)
variable (v : Look w.peel.hubs (hopBack x) w.peel.parts)
include w
open Stages
open Phys Phys.Bands Packing


theorem retained_layer (b : Layered n x) (i : Fin n)
    (l : w.guide.stage.level i = 2) (big : (startHubs R x.1.1).Broad (R.ofAxis i))
    (old : ∀ j, j ∈ w.guide.stage.groupAt i → w.dye j = true → R.ofAxis j = R.ofAxis i) :
    Wedge.home R i = w.guide.stage.pin i ∨
      w.dye (Wedge.home R i) = true ∧ w.dye (w.guide.stage.pin i) = false := by
  let _ : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨R.hub k,R.own k⟩)
  have y : RegionTrees 0 (startHubs R x.1.1) (piles n x) w.dye :=
    (layered_iff w.state.root.data).mp b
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

