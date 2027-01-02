import NR15.Flag.PaleVac
import NR15.Flag.PaleNull
import NR15.Flag.PalePower

/-! A run with fixed black axes and pivot. All side vectors are
monochromatic, and every old arm has zero coordinate at that pivot. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {u n : ℕ} {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}

open TF
namespace Pale
variable [Fintype U] {d : ↥(TF.Children z k) → Ledger F N L}
    (a : Data A τ f pay R p s h P T)
    (e : ∃ i, (h i).2.1 ≠ 0)
    (c : Calendar A τ f pay s z.hubs (Drain.before R p h) z.pile z.parts (z.boss ⁻¹' T) q)
    (safe : Safe (Recover.restore z.split q z.boss P) T)
    (m : k ∈ T)
    (seen : ∀ i, (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s)



variable [Fintype L]

variable [DecidableEq F] (valid : ∀ i, (d i).Ranked (q i.val) (z.hubs.hub i.val))



variable {b : ↥(Children z k)} (retain : z.hubs.hub b.val = R.hub k)
    (plain : ∀ t : ↥(Children z k), t ≠ b → ∀ i, z.hubs.ofAxis i = t.val → s i = -1)
    (binary : ∀ i, s i = 1 ∨ s i = -1)

abbrev Pair (d : ↥(Children z k) → Ledger F N L) (b : ↥(Children z k)) :=
  Ordered.Side (unit d) b

include seen c in
theorem location (t : ↥(Children z k)) (j : (d t).Slot) (i : Fin N)
    (g : faces d t j i ≠ 0) : z.hubs.ofAxis i = t.val ∧ i ≠ z.hubs.hub t.val := by
  cases j with
  | none => exact (g rfl).elim
  | some j => exact Ledger.inside (z.loaded.shape c.data.odd) c.labels.1.forgetful (seen t) j i g

include seen c in
theorem zero (t : ↥(Children z k)) (j : (d t).Slot) :
    (contact z).val (axis F (z.hubs.hub t.val)) (faces d t j) = 0 := by
  apply TF.inside_zero
  intro i u l g
  have y : i = z.hubs.hub t.val := by_contradiction fun n => u (by simp [axis,n])
  rw [y,z.hubs.own]
  exact (location c seen t j l g).1.symm

include plain in
theorem white (r : Pair d b) : s (z.hubs.hub (lights (unit d) b r)) = -1 :=
  plain r.val.1 r.prop _ (z.hubs.own _)

include plain seen c in
theorem leaves (r : Pair d b) : solid s (-1) (wings (unit d) (faces d) b r) :=
  fun i g => plain r.val.1 r.prop i (location c seen r.val.1 _ i g).1
end Pale
end NR15.Flag.Ordered
