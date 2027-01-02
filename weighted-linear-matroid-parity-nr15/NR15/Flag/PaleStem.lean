import NR15.Flag.PaleWing

/-! Coordinates of the old arms and the new two-dimensional
supports after the local hub projection. -/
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

local notation "M" => removeStem F (Hubs.hub R k)
local notation "J" => axis F (Hubs.hub R k)
local notation "f₁" => trial z k
local notation "A₁" => contact z
local notation "origin" => Pale.index (unit d) b

abbrev lo (q : Pair d b) := first (F:=F) z.hubs.hub q
abbrev hi (q : Pair d b) := second (faces d) q

include retain
theorem lo_fixed (u : Pair d b) : M (lo u) = lo u := by
  apply keeps
  have v : R.hub k ≠ z.hubs.hub (lights (unit d) b u) := by
    rw [← retain]
    intro h
    have t := congrArg z.hubs.ofAxis h
    rw [z.hubs.own,z.hubs.own] at t
    exact u.prop (Subtype.ext t.symm)
  exact Pi.single_eq_of_ne v 1

include c seen
theorem hi_fixed (u : Pair d b) : M (hi u) = hi u := by
  apply keeps
  by_contra n
  have g : z.hubs.ofAxis (R.hub k) = u.val.1.val :=
    (location c seen u.val.1 u.val.2.val _ n).1
  rw [← retain,z.hubs.own] at g
  exact u.prop (Subtype.ext g.symm)

include a e safe m
theorem stem (j : (d b).Slot) (t : j ≠ unit d b) :
    top d (origin none j) = faces d b j := by
  rw [projected a e c safe m seen]
  have f : f₁ (axis F (z.hubs.hub b.val)) = 1 := by rw [retain,trial_hub]
  have stop : M (axis F (z.hubs.hub b.val)) = 0 := by rw [retain,stops]
  have z₀ (i : (d b).Slot) (_ : i ≠ unit d b) : M (faces d b i) = faces d b i := by
    apply keeps
    rw [← retain]
    exact (boxes seen b).free _
  exact Pale.base (A:=A₁) (seed:=unit d) (w:=faces d) (m:=b) (stem:=z.hubs.hub) f stop z₀ j t
end Pale
end NR15.Flag.Ordered
