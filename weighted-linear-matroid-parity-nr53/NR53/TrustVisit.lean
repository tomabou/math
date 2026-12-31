import NR53.BadgeBoard
import NR53.Registry

/-! Clip the horizon at the actual next event, including a pop. A clipped inspection has precisely the contact map and elapsed time of the stacked execution. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Phys Wedge Wedge.Recover
variable {F : Type} [Field F] [DecidableEq F] {U H : Type} [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {P : H → FamilyOut F (Fin n)}
  {x x' : Cabinet F} {f : Fin n → Prop} {m : Fin n → Fin n}
  {i j : Fin n} {k : H} {p : ℕ}
  {α : Fin n → Fin p → Prop} {v v' : Inventory F (Fin p) n}
  {Q : H → Tagged F (Fin n) (Fin p)} 
open scoped Classical

def singleVisit (x : Cabinet F) : Drive F :=
  (x.1.1.1,x.1.1.2.1,elapsed x,fun _ => elapsed x)

namespace Look
variable (w : Look R x P)
include w

theorem clipped_root : OnRoot R (singleVisit x) :=
  ⟨w.state.root.data,w.state.root.pair,w.state.root.base,w.state.root.same⟩

theorem clipped_safe : w.guide.Safe D.B D.c (evalAt n (singleVisit x).1.2) (singleVisit x).2.1
    (fun i => due (singleVisit x) (contact x) i.val) (elapsed x) := by
  refine ⟨fun i => ?_,w.safe.2⟩
  simp [due,singleVisit]

theorem clip_time : (travel (singleVisit x)).2 = elapsed x := by
  have e := w.clipped_root.ticks_spec (y:=singleVisit x) (z:=contact x) (g:=w.guide) (t:=elapsed x) w.view
  refine le_antisymm ?_ (e.mpr ⟨le_rfl,w.clipped_safe⟩)
  exact ((w.clipped_root.ticks_spec (y:=singleVisit x) (z:=contact x) (g:=w.guide) w.view).mp le_rfl).1

def cut : Inspection R (singleVisit x) where
  root := w.clipped_root
  guard _ := le_rfl
  res := w.res
  guide := w.guide
  view := w.view
  prefer := w.prefer
  pos := w.clip_time.symm ▸ w.pos
  le := w.clip_time.le
  safe := by rw [w.clip_time];exact w.clipped_safe
  event r := (w.clip_time.ge.not_gt r).elim

end Look

end NR53.Front
