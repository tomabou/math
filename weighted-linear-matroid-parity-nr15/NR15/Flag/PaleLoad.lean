import NR15.Flag.PaleToken
import NR15.Flag.PaleArm

/-! A direct carrier for the stage where the child retaining the
old hub acquires only white pairs. -/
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

abbrev Entry (d : ↥(TF.Children z k) → Ledger F N L) := ∀ i,(d i).Slot

def raw (d : ↥(TF.Children z k) → Ledger F N L) :=
  sheet (contact z) (trial z k) z.hubs.hub (unit d) (faces d)

def top (d : ↥(TF.Children z k) → Ledger F N L) := z.L₀ ∘ raw d

def chooseLedger (d : ↥(TF.Children z k) → Ledger F N L) (path : Fin n → Entry d)
    (χ u : Fin n → ℤ) : Ledger F N L where
  n := n
  column := top d ∘ path
  marks := sum (named d) ∘ path
  tint := χ
  price := u

include a e c safe m seen in
theorem covers (i : Fin N) (u : R.ofAxis i = k) (g : i ≠ R.hub k) :
    axis F i ∈ span F (Set.range (top d)) := by
  refine span_mono ?_ (TF.off_axis a.saved a.odd c.labels.1.forgetful
    ((Calendar.panel a e z c).sound safe) m (c.sound (Calendar.lower a c safe))
    (boxes seen) u g)
  rintro _ ⟨b,rfl⟩
  obtain ⟨x,rfl⟩ := onto (unit d) b
  exact ⟨x,rfl⟩
end Pale
end NR15.Flag.Ordered
