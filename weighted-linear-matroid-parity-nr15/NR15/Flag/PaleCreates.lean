import NR15.Flag.PaleBatchRead

/-! The numerical row of a pale pair gives both shape witnesses
by parity of the final output position. -/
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

local notation "f₁" => trial z k
local notation "A₁" => contact z
local notation "origin" => Pale.index (unit d) b

variable {π : ↥(Children z k) → ℕ} (g : Agenda d b π n)



open Bundle
variable {d₀ : Ledger F N L} {x : Batch.Input F} {src : ℕ → L} {i₀ j₀ : ℕ}
    {u₀ : Pair d b}


structure Creates (u : Pair d b) (x : Batch.Input F) (src : ℕ → L) (i : ℕ) : Prop where
  valid : i < Batch.pairs x
  left : Batch.axisAt F N (Batch.row x i).2.1.1 = lo u
  right : Batch.axisAt F N (Batch.row x i).2.1.2.1 = hi u
  tags : named d (zoneOf u) (Pale.pick u) = {src i}
  pivot : (Batch.row x i).2.2.1 = charge z k
  blank : (Batch.row x i).2.2.2.1 = wages d ⟨zoneOf u,none⟩
  arm : (Batch.row x i).2.2.2.2 = wages d (address d u.val)

namespace Creates
variable (c₀ : Creates u₀ x src i₀)
include c₀

theorem at_row (d₀ : Ledger F N L) (e : j₀ / 2 = i₀) :
    Writes d₀ u₀ j₀ (Batch.read (Batch.bundle x) j₀)
      (Batch.column N x) (Batch.marks d₀ x src) (Batch.rates (Batch.bundle x)) := by
  have t : j₀ < Batch.width x := by unfold Batch.width;have := c₀.valid;omega
  refine ⟨?_,?_,?_⟩
  · rw [Batch.shape t,e,c₀.left,c₀.right]
  · rw [Batch.marks,e,c₀.tags]
  rw [Batch.amount t,e,c₀.pivot,c₀.blank,c₀.arm]

theorem first (d₀ : Ledger F N L) :
    Writes d₀ u₀ (2*i₀)
      (Counter.emit (Counter.ready (Batch.handle x),(Batch.row x i₀).1)).1
      (Batch.column N x) (Batch.marks d₀ x src) (Batch.rates (Batch.bundle x)) := by
  rw [← Batch.even c₀.valid]
  exact c₀.at_row d₀ (by omega)

theorem second (d₀ : Ledger F N L) :
    Writes d₀ u₀ (2*i₀+1)
      (Counter.emit (Counter.ready (Batch.handle x),(Batch.row x i₀).1)).2
      (Batch.column N x) (Batch.marks d₀ x src) (Batch.rates (Batch.bundle x)) := by
  rw [← Batch.odd c₀.valid]
  exact c₀.at_row d₀ (by omega)

end Creates
end Pale
end NR15.Flag.Ordered

