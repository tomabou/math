import FastLDMI.TS2.Glue.Base

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Glue

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)}

namespace Open
variable (d : Open P C x L X) (a : Surface P C x L)
    (s : Span C e) (z : ∀ i, e (heads i).val = i.val)

def family : Shelf heads K where
  item i := X.read (fun j : Part (NamesAt x e) i => e j.val)
  valid i := ((d.named s i).correct (a.child s i) _ (z i)).choose

include d a s z

theorem sound (i : Names (x.m ∘ e)) :
    ((d.family a s z).valid i).exact (Outputs P x L e i) (cutMask (NamesAt x e) univ i) := by
  have w : cutMask (NamesAt x e) univ i = (· ⊆ univ) := by
    funext J
    exact propext (iff_of_true (fun _ _ => (mem_cut _).mpr (mem_univ _)) (subset_univ _))
  rw [w]
  exact ((d.named s i).correct (a.child s i) _ (z i)).choose_spec

theorem full : (d.family a s z).slots.usable = univ := by
  apply eq_univ_of_forall
  intro i
  exact ((d.family a s z).usable ⟨i,rfl⟩).mpr (mem_univ _)

theorem hub (i : U) : e ((d.family a s z).slots.hub i) = x.m (e i) :=
  Surface.fullHead z i

theorem height (i : U) : (d.family a s z).slots.height i = X.height (e i) :=
  (d.family a s z).height ⟨i,rfl⟩

theorem rows : (d.family a s z).rows = X.grade.submatrix e e := by
  ext i j
  let v : Part (NamesAt x e) (NamesAt x e i) := ⟨i,rfl⟩
  rw [show (d.family a s z).rows i = _ from (d.family a s z).row v]
  by_cases t : NamesAt x e j = NamesAt x e i
  · exact congrFun (atV_lone _ (NamesAt x e i) _) ⟨j,t⟩
  have b := (d.blocks (s.mem i) (fun m => t (name_eq.mpr m.symm))).2.2.2
  rw [submatrix_apply,b]
  exact congrFun (atV_lone_ne _ t _) ⟨j,rfl⟩

theorem mask {D : Finset U} (w : (d.family a s z).slots.Allowed D) (j : U) :
    j ∈ (d.family a s z).mask D ↔ ∃ i ∈ D, e j ∈ X.output (e i) := by
  let q := d.family a s z
  let p := q.read D
  let g := NamesAt x e
  let y : Part g (g j) := ⟨j,rfl⟩
  have u : j ∈ q.mask D ↔ y ∈ (q.valid (g j)).flag.support (p (g j)) := by
    rw [← mem_cut (x := y) g]
    exact iff_of_eq (congrArg (y ∈ ·) (congrFun (q.mask_at D) (g j)))
  have r : ∀ w : q.Label (g j), y ∈ (q.valid (g j)).flag.support w ↔
      e j ∈ X.output (e (Shelf.idx w)) :=
    fun _ => mem_filter.trans (and_iff_right (mem_univ _))
  rw [u,r]
  have m : q.selected p = D := Shelf.read_ok w
  constructor
  · intro t
    refine ⟨_,?_,t⟩
    rw [← m,Shelf.included]
    intro n
    have b := (q.valid (g j)).empty _ (p (g j)).property |>.mpr n
    have c := (r _).mpr t
    change y ∈ (q.item (g j)).pick _ at c
    rw [b] at c
    exact notMem_empty _ c
  rintro ⟨i,t,h⟩
  have e' : g i = g j := by
    apply name_eq.mpr
    by_contra v
    exact (d.blocks (s.mem i) v).1 h
  rw [← m] at t
  rw [((Shelf.select_iff e').mp t).1]
  exact h

end Open

end Glue

end
end FastLDMI.TS2
