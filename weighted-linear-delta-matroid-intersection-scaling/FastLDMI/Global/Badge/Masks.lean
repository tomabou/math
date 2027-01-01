import FastLDMI.Global.Badge.Shelf

/-! # Flattening a selected local label into physical axes -/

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
include d a s z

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

end Ready

end
end FastLDMI.Global.Badge
