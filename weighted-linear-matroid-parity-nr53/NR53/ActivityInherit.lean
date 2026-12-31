import NR53.ActivityLook
import NR53.ActivityChild
import NR53.ActivityProjection

/-! The ordered tree after installation and before release is exactly the forest to which the old and new supports are compared. -/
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
open Phys Phys.Bands Packing
open Activity
variable {i : Fin n} {M : Finset (Fin n)}

theorem roots_ordered (b : Ordered n x) : Phys.Bands.Forest w.parts w.stored w.dye := by
  let _ : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨R.hub k,R.own k⟩)
  have d := w.state.root.data
  have v : Forest (startHubs R x.1.1) (piles n x) (side (small n (litData x.1.1).1.2)) :=
    (Bands.neat d).mp b
  have g := w.state.root.lit
  have a : Sticky w.guide (litData x.1.1).1.2 := guided_sticky g w.view
  have l (i) : side (small n (litData x.1.1).1.2) i = true ↔ i.val < (litData x.1.1).1.2 :=
    by simp [side,small]
  have m : (startHubs R x.1.1).NoInside (trimmed D x.1.1.1.2).B := by
    intro i j r
    have u := w.state.clean i j r
    simp [trimmed,tightMatrix,matrix_at,u]
  have q : Forest w.parts w.stored (side (small n x.1.1.1.1.1.2)) :=
    v.keep w.guide x.1.1.1.1 a l g.color g.mono m g.color D.form D.c
  exact q

include v
theorem cold_group (l : v.guide.stage.level i ≠ 2) :
    (↑(v.guide.stage.groupAt i) : Set (Fin n)) = {j | w.peel.pin j = w.peel.pin i} := by
  ext j
  constructor
  · intro h
    have h' : j ∈ v.guide.stage.groupAt i := h
    have r := v.guide.stage.member.mp h'
    rw [w.cold_child v l,w.cold_child v (i:=j) (by rw [Stage.group_same h'];exact l)] at r
    exact r
  intro h
  change w.peel.pin j = w.peel.pin i at h
  have g := w.arrives.joins v.prefer
  exact v.guide.stage.member.mpr ((g.coarser j).symm.trans
    ((congrArg v.guide.stage.pin h).trans (g.coarser i)))

end

/-! A shrinking child with at least three members and all the parent's row axes keeps the old pivot. The recorded tree permits changing sides, while the active projection forbids such a change. -/
section

include w
open Stages
open Phys Phys.Bands Packing
open Activity
variable {i : Fin n} {M : Finset (Fin n)}

include v
theorem inherits (o : Ordered n x) (l : v.guide.stage.level i ≠ 2)
    (e : 3 ≤ (v.guide.stage.groupAt i).card)
    (r : ∀ j ∈ w.guide.stage.groupAt i, w.dye j = true → j ∈ v.guide.stage.groupAt i) :
    linked w.dye (v.guide.stage.pin i) (w.guide.stage.pin i) := by
  have d := w.cold_group v l
  have m := three_wide e (w.peel.pin i)
  rw [d] at m
  rw [w.cold_child v l]
  refine (child_seen w.peel i).path (w.roots_ordered o _) m ?_
  intro j y t
  rw [← d]
  exact r j (w.guide.stage.member.mpr (congrArg Subtype.val y)) t

theorem continuous (o : Ordered n x) (l : v.guide.stage.level i ≠ 2)
    (e : 3 ≤ (v.guide.stage.groupAt i).card)
    (r : ∀ j ∈ w.guide.stage.groupAt i, w.dye j = true → j ∈ v.guide.stage.groupAt i)
    (k : ∀ j ∈ w.guide.stage.groupAt i, w.dye (w.guide.stage.pin i) = w.dye j →
      j ∈ v.guide.stage.groupAt i) (u : w.guide.stage.level i = 1) (h : w.guide.stage.pin i = i) :
    Falling v.guide.stage i := by
  obtain ⟨b,g,_⟩ := w.cold_transfer v l u k
  rcases w.inherits v o l e r with z|⟨z,f⟩
  · exact .inr ⟨b,z.trans h⟩
  · simp [g,z] at f

end

end Look

end NR53.Front
