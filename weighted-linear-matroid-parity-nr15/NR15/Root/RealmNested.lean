import NR15.Root.RealmAllowed

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [DecidableEq F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
  {e : ℕ → Hall.Role (Axis I Y) F} {R V H P : Finset ℕ} {j₀ : ℕ}

theorem names_remove (W Z : Finset I) (Y : J → Type) [∀ i, DecidableEq (Y i)] :
    namesOf Y (W \ Z) = namesOf Y W \ namesOf Y Z :=
  image_sdiff _ _ (names_inj Y)

theorem nested (g : Slots.First rank o) (r : Slots.Weak rank a b)
    (v : Nonsingular (augmented M) (used o a U))
    (p : Nonsingular (remaining M o a U) (next o a b Z))
    (z : Disjoint U Z) (q : Disjoint (U ∪ Z) W) (u : Slots.Weak rank b c) :
    Nonsingular (remaining M o b (U ∪ Z)) (next o b c W) ↔
      Nonsingular (remaining M o a U) (next o a c (Z ∪ W)) := by
  have t := (advance (g.keep r) z v).mp p
  rw [advance (g.keep u) q t,
    advance (g.keep (r.trans u)) (disjoint_union_right.mpr ⟨z,(disjoint_union_left.mp q).1⟩) v,
    union_assoc]


variable (w : Claim (remaining M o a U) rank o a S D h W R V e i x P)
    (d : Delivered (remaining M o a U) rank o a S W V e i x P b Z)
    (g : Slots.First rank o) (v : Nonsingular (augmented M) (used o a U))
    (p₀ : Disjoint U W)
include w d g v p₀

theorem Claim.after :
    Within (remaining M o b (U ∪ Z)) rank o b (W \ Z) (activeSet rank o b S) := by
  intro c r Y₀ m a
  have t : Disjoint (U ∪ Z) Y₀ := disjoint_union_left.mpr
    ⟨p₀.mono_right (m.trans sdiff_subset),disjoint_left.mpr fun _ u q => (mem_sdiff.mp (m q)).2 u⟩
  have q := (nested g d.rise v d.accepted (p₀.mono_right d.available) t r).mp a
  exact w.allowed d r (union_subset d.available (m.trans sdiff_subset)) q

theorem Claim.flush (u : Alt M) :
    Hollow.Flush (remaining M o a U) (Hall.mass e (pair (pivot I o a i) x) P)
      (remaining M o b (U ∪ Z)) (activeSet rank o b S ∪ namesOf Y (W \ Z)) := by
  rw [w.mass d]
  have t := w.realm.slice subset_union_left w.file.yard.all
  refine flushing u (g.keep d.rise) (p₀.mono_right d.available) v d.accepted
    (disjoint_union_right.mpr ⟨disjoint_right.mpr (fun _ m => t.new_off g d.rise m),?_⟩)
  refine disjoint_right.mpr ?_
  intro l m
  obtain ⟨k,n,rfl⟩ := mem_image.mp m
  simp only [mem_union,used,next_unit]
  exact fun y => y.elim
    (fun z => disjoint_left.mp p₀ z (mem_sdiff.mp n).1) (mem_sdiff.mp n).2

end NR15.Root.Board
