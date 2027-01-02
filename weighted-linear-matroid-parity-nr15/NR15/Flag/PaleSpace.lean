import NR15.Flag.PaleGrade

/-! Every emitted column is supported inside the parent, off the
retained stem. -/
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

variable {π : ↥(Children z k) → ℕ} (g : Agenda d b π n)

include c seen in
theorem lives (b : Entry d) : raw d b ∈ zone F (grove R k) := by
  have show0 := fun i => Shadow.shows_exact (z.loaded.shape c.data.odd) c.labels.1.forgetful (seen i)
  apply zone_iff.mpr
  intro i p
  by_contra n
  have no (j : Cells d) : coords d j i = 0 :=
    by_contradiction fun t => n (zone_iff.mp (Shadow.at_parent show0 j) i t)
  apply p
  let f := coord F i
  exact Heavy.project_zero (contact z) (trial z k) _ f
    (Heavy.kills (o:=owner (unit d)) (stem:=z.hubs.hub)
      (v:=vector (unit d) (faces d)) (fun j => no ⟨j.1,none⟩)
      (by
        rintro ⟨j,⟨_|u,h⟩⟩
        · exact (h rfl).elim
        exact no ⟨j,some u⟩) (select (unit d) b))

include a e c safe m seen in
theorem outside (b : Entry d) (i : Fin N) (g : top d b i ≠ 0) :
    R.ofAxis i = k ∧ i ≠ R.hub k := by
  rw [projected a e c safe m seen,removeStem,bit] at g
  split at g
  next h => exact ⟨zone_iff.mp (lives c seen b) i g,h⟩
  exact (g rfl).elim

include a e c safe m seen in
theorem changed (x : Entry d) {r : ℤ} (h₀ : solid (Drain.before R p h) r (top d x)) :
    solid p (r - (h (R.hub k)).1) (top d x) := by
  apply price_rise a.saved h₀ (fun i m₀ => (outside a e c safe m seen x i m₀).1)
  exact by_contradiction fun h₁ => (outside a e c safe m seen x _ h₁).2 rfl
end Pale
end NR15.Flag.Ordered
