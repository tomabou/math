import NR15.Flag.PaleWing

/-! Every nonzero tuple is identified by one sparse pair record
and the incumbent arm, which must be black if both occur. -/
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

def pigment (d : ↥(Children z k) → Ledger F N L) (b : ↥(Children z k)) :=
  extra (0:ℤ) (d b).tint

include seen in
theorem core (b : ↥(Children z k)) (j : (d b).Slot) (t : j ≠ unit d b) :
    solid s (pigment d b j) (faces d b j) := by
  rcases j with _|l
  · exact (t rfl).elim
  exact (seen b).hues l

include seen binary in
theorem bits (b : ↥(Children z k)) (j : (d b).Slot) (t : j ≠ unit d b) :
    pigment d b j = 1 ∨ pigment d b j = -1 := by
  rcases j with _|l
  · exact (t rfl).elim
  obtain ⟨i,u⟩ := Function.ne_iff.mp (Ledger.Valid.nonzero (R:=z.hubs) (Q:=q) (seen b) l)
  rw [← core seen b _ t i u]
  exact binary _

include c seen plain retain binary in
theorem sparse (x : Entry d) (n : top d x ≠ 0) :
    (x = Pale.index (unit d) b none (x b) ∧ x b ≠ unit d b) ∨
    ∃ u : Pair d b, x = Pale.index (unit d) b (some u) (x b) ∧
      (x b = unit d b ∨ pigment d b (x b) = 1) := by
  have f : Wedge.Priced 0 s 0 (-s (z.hubs.hub b.val)) (trial z k) (trial z k) := by
    rw [retain];exact trial_priced z k
  exact classify (white (d:=d) plain) (leaves c seen plain) binary (contact_compatible z) f
    (core seen b) (bits seen binary b) x (fun g => n (show z.L₀ (raw d x) = 0 by rw [show raw d x = 0 from g,map_zero]))
end Pale
end NR15.Flag.Ordered
