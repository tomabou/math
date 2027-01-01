import FastLDMI.Platter.Panel

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small
noncomputable section
set_option synthInstance.maxSize 1800
variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U]
    {P : Input V K} {L A B : Matrix V V K} {x : Bed V K} {X : Store V K}
    {m : V → V} {h i j : V} {e : U → V} {k : U}
    {Y : Badge.Info V K} {Z : V → Badge.Info V K} {H D : Finset V}
    {z : V → Spoke.Cell V K} {u : Record U K} {v : Axis V} {a : Axis U}
    {N M R γ b c t n f : ℕ} {ε : ℝ}

theorem image (s : Span (region All m h) e) (d : Badge.Contained (region All m h) Y)
    (i : U) : ((Y.read e).pick i).image e = Y.output (e i) := by
  ext j
  constructor
  · intro p
    obtain ⟨t,l,rfl⟩ := mem_image.mp p
    exact (mem_filter.mp l).2
  intro r
  have v : region All m h j := by
    by_contra n
    exact (d _ (s.mem i) _ n).1 r
  obtain ⟨j,rfl⟩ := s.fill _ v
  exact mem_image_of_mem e (mem_filter.mpr ⟨mem_univ _,r⟩)

theorem size (s : Span (region All m h) e) (d : Badge.Contained (region All m h) Y)
    (i : U) : ((Y.read e).pick i).card = (Y.output (e i)).card := by
  rw [← image s d,card_image_of_injective _ s.inj]

namespace Showing
variable (d : Showing P x L Y) (s : Surface P All x L)
include d s

theorem affordable (b : Short x.m Y H) : (d.shelf s).Affordable H 1 := by
  intro i n j
  have l : Span (region All x.m i.val) (Subtype.val : Part (name x.m) i → V) :=
    s.child (Span.all V) i
  have g := (d i.val (s.name_center (Span.all V) i).2).contained
  change Y.height j.val.val ≤ 1 * ((Y.read Subtype.val).pick j.val).card
  rw [one_mul,size l g]
  apply b
  rwa [(name_is _ i).mp j.val.property]

theorem mask (w : (d.shelf s).slots.Allowed D) (j : V) :
    j ∈ (d.shelf s).mask D ↔ ∃ i ∈ D, j ∈ Y.output i := by
  let q := d.shelf s
  let p := q.read D
  let g := name x.m
  let y : Part g (g j) := ⟨j,rfl⟩
  have u : j ∈ q.mask D ↔ y ∈ (q.valid (g j)).flag.support (p (g j)) := by
    rw [← mem_cut (x := y) g]
    exact iff_of_eq (congrArg (y ∈ ·) (congrFun (q.mask_at D) (g j)))
  have r : ∀ w : q.Label (g j), y ∈ (q.valid (g j)).flag.support w ↔
      j ∈ Y.output (Shelf.idx w) :=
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
    exact (d.separated s v).1 h
  rw [← m] at t
  rw [((Shelf.select_iff e').mp t).1]
  exact h

end Showing

end
end FastLDMI.Platter
