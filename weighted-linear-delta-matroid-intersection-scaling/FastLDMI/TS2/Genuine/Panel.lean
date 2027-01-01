import FastLDMI.TS2.Genuine.Request

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Genuine

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)}

theorem Open.named (d : Open P C x L X) (s : Span C e) (j : Names (x.m ∘ e)) :
    Done P (region C x.m j.val) j.val x.q L X := by
  obtain ⟨i,_,z⟩ := mem_image.mp j.property
  rw [← z]
  exact d _ (s.mem i)

theorem Open.blocks (d : Open P C x L X) (a : C i) (b : x.m i ≠ x.m j) :
    j ∉ X.output i ∧ X.physical i j = 0 ∧ X.transform i j = 0 ∧ X.grade i j = 0 :=
  (d i a).supported i ⟨a,rfl⟩ j (fun u => b u.2.symm)


namespace Open
variable (d : Open P C x L X) (a : Surface P C x L)
    (s : Span C e) (z : ∀ i, e (heads i).val = i.val)

def family : Shelf heads K where
  item i := X.read (fun j : Part (NamesAt x e) i => e j.val)
  valid i := ((d.named s i).correct (a.child s i) _ (z i)).toBoard

include d a s z

theorem sound (i : Names (x.m ∘ e)) :
    Valid (heads i) (Outputs P x L e i) ((d.family a s z).item i) :=
  (d.named s i).correct (a.child s i) _ (z i)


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

theorem Open.frame (d : Open P C x L X) (a : Surface P C x L)
    (t : Span C e) (z : ∀ i, e (heads i).val = i.val) :
    Frame X x e (d.family a t z).slots :=
  ⟨d.hub a t z,d.full a t z,funext (d.height a t z)⟩

theorem stamped (y : Stamp X Y e k u) (d : Open P C x L X) (a : Surface P C x L)
    (t : Span C e) (z : ∀ i, e (heads i).val = i.val)
    (v : ∀ i ∈ u.indices, (d.family a t z).slots.Allowed (u.pick i)) :
    Y.read e = (d.family a t z).combine k u := by
  have w : ∀ i, i ≠ k → i ∈ u.indices := fun i p => by simp [y.indices,p]
  have r : ∀ i, (Y.read e).pick i = ((d.family a t z).combine k u).pick i := by
    intro i
    ext j
    by_cases p : i = k
    · simp [p,Info.read,Shelf.combine,y.pick]
    simp [Info.read,Shelf.combine,y.pick,p,d.mask a t z (v _ (w _ p))]
  unfold Info.read Shelf.combine
  congr 1
  · rw [y.indices,insert_erase (mem_univ _)]
  · exact funext y.height
  · rw [d.rows a t z,y.grade]
  exact funext r



end Genuine

end
end FastLDMI.TS2
