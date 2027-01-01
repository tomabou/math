import FastLDMI.Global.Badge.Info

/-! # The disjoint virtual labels above a solved surface -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Badge
open Polar Bundle Arms Arbor Finder
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)}

namespace Ready
variable (d : Ready P C x L X) (a : Surface P C x L)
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

theorem ordered : (d.family a s z).slots.Ordered := by
  apply Shelf.ordered
  intro i j _ k _ t
  exact (a.child s i).inj ((d.named s i).distinct _ _
    ((a.child s i).mem j) ((a.child s i).mem k) t)

theorem rows : (d.family a s z).rows = X.grade.submatrix e e := by
  ext i j
  let v : Part (NamesAt x e) (NamesAt x e i) := ⟨i,rfl⟩
  rw [show (d.family a s z).rows i = _ from (d.family a s z).row v]
  by_cases t : NamesAt x e j = NamesAt x e i
  · exact congrFun (atV_lone _ (NamesAt x e i) _) ⟨j,t⟩
  have b := (d.blocks (s.mem i) (fun m => t (name_eq.mpr m.symm))).2.2.2
  rw [submatrix_apply,b]
  exact congrFun (atV_lone_ne _ t _) ⟨j,rfl⟩

end Ready

end
end FastLDMI.Global.Badge
