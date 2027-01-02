import NR15.Flag.PaleStem
import NR15.Flag.PaleCover

/-! The closed formula handles the blank and nonblank incumbent
as two entries of a single row. -/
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

def row (u : Pair d b) (j : (d b).Slot) (v : Fin N → F) :=
  if j = unit d b then f₁ v
  else (A₁).val (faces d b j) v - f₁ (faces d b j) * (A₁).val J v

include c seen plain in
theorem hidden (u : Pair d b) : f₁ (paired A₁ J (lo u) (hi u)) = 0 := by
  apply pale s (contact_compatible z) (trial_priced z k) _ (leaves c seen plain u)
  intro i h
  have t : i = z.hubs.hub (lights (unit d) b u) :=
    by_contradiction fun n => h (Pi.single_eq_of_ne n 1)
  subst i
  exact white plain u

include a e c safe m seen plain retain
theorem side (u : Pair d b) (j : (d b).Slot) :
    top d (origin (some u) j) = twin (lo u) (hi u) (row u j (lo u)) (row u j (hi u)) := by
  rw [projected a e c safe m seen,row,row]
  by_cases v : j = unit d b
  · subst j
    rw [ite_eq_left rfl,ite_eq_left rfl]
    exact entry (d:=f₁) (A:=A₁) u (lo_fixed retain u) (hi_fixed c seen retain u)
  rw [ite_eq_right v,ite_eq_right v]
  have f : f₁ (axis F (z.hubs.hub b.val)) = 1 := by rw [retain,trial_hub]
  have stop : M (axis F (z.hubs.hub b.val)) = 0 := by rw [retain,stops]
  have quiet := hidden c seen plain u
  rw [← retain] at quiet
  have p := Pale.extend f stop u (lo_fixed retain u) (hi_fixed c seen retain u)
    (zero c seen u.val.1 u.val.2.val) quiet j v (zero c seen b j)
  rw [retain] at p
  exact p
end Pale
end NR15.Flag.Ordered
