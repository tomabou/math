import NR53.StillParts

/-! The tests on unused coordinates also survive simultaneous
openings away from those coordinates. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical

section
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n}
  {a t : ℕ}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable {k : H} {o : H → Prop} {d : H → Plate F n}
namespace Peel
variable {y : Drive F}
  (z : Peel R (paint n y) (evalAt n y.1.2) h P o) (v : OnRoot R y)
variable {Z : Set (Fin n)} (u : ∀ i ∈ Z, ¬o (R.ofAxis i))

include u

theorem rigid : Rigid R z.hubs Z := by
  refine ⟨fun i a => (z.trivial i (u i a)).2.1,?_⟩
  intro i a j
  constructor
  · intro e
    rw [← z.belongs,← z.belongs i,e]
  · intro e
    have b : ¬o (R.ofAxis j) := by rw [e]; exact u i a
    apply Subtype.ext
    change z.pin j = z.pin i
    rw [(z.trivial j b).2.1,(z.trivial i (u i a)).2.1,Wedge.home,Wedge.home,e]

theorem row {i : Fin n} (a : i ∈ Z) : z.mat i = z.ray (D.B i) := by
  ext j
  obtain ⟨e,_,h⟩ := z.trivial i (u i a)
  rw [z.mat_at,z.ray_at,e,h,zero_mul,add_zero,zero_add]

theorem without : z.split.Silent Z := by
  intro i a
  obtain ⟨e,_,h⟩ := z.trivial i (u i a)
  refine ⟨?_,?_⟩
  · change z.L (Skew.axis F i) = _
    rw [z.shear.entry,e,zero_smul,add_zero]
  · intro j
    change (matrixForm z.K_alt).val _ _ = _
    rw [matrix_at,h]

theorem mirror [Finite H] : Mirror Z (Join P (working R Z))
    (Join z.parts (working z.hubs Z)) (matrixForm D.form) (matrixForm z.alt) := by
  rw [← (z.rigid u).symm.inverse z.belongs]
  have m := z.loaded.shape paint_odd
  apply Mirror.symm
  apply z.split.by_groups (f := z.boss) (z.without u) _ (m.central paint_odd) z.backed
  intro k w b a t r
  exact (m.place _ r).more (fun i e => (z.belongs i).symm.trans (congrArg z.boss e))

end Peel
end

/-! Composition of the two changes of coordinates for an inspection.
Both maps are silent on the parts excluded from the current problem. -/
section
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
namespace Look
variable (w : Look R x P)
variable {Z : Set (Fin n)}

include w

variable (a : w.guide.Keeps Z)
include a

end Look
end

/-! A strict margin greater than the remaining time ensures the
clock does not touch the deferred pairs, even at the last step. -/
section
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
variable {Z : Set (Fin n)} {x' : Cabinet F}

structure Shelter (R : Hubs D H) (x : Cabinet F) (Z : Set (Fin n)) : Prop where
  whole : ∀ i ∈ Z, ∀ j, R.ofAxis j = R.ofAxis i → j ∈ Z
  base : ∀ i ∈ Z, (leftTime x:ℤ) < evalAt n x.1.1.1.2 i + x.1.1.2.1
  edge : ∀ i ∈ Z, ∀ j, (leftTime x:ℤ) < evalAt n x.1.1.1.2 i + evalAt n x.1.1.1.2 j

namespace Look
variable (w : Look R x P) (z : Shelter R x Z)
include w z

end Look

end

end NR53.Front
