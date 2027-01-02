import NR15.Flag.PaleCreates
import NR15.Flag.PaleBatchResult

/-! The order within a single layer is arbitrary. Across distinct
layers all newly installed pairs precede all older ones. -/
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


def Installed (d₀ D : Ledger F N L) (x : Batch.Input F) (src : ℕ → L)
    (first total : ℕ) (price : ℤ) :=
  Fringe.Shape d₀ D (2*first) (2*total) (Batch.column N x)
    (Batch.marks d₀ x src) (Batch.rates (Batch.bundle x)) (Batch.seat x) price

theorem seeds (d₀ : Ledger F N L) (x : Batch.Input F) (src : ℕ → L) :
    Installed d₀ d₀ x src (Batch.pairs x) 0 (Batch.seat x) :=
  Fringe.Shape.empty

theorem Installed.complete {D : Ledger F N L}
    (v : Installed d₀ D x src 0 (Batch.pairs x) (Batch.exitPrice x)) :
    Batch.Shape d₀ D x src := v

namespace RankedPairs
variable (o : RankedPairs d b n) (st : Stores d₀ (Batch.handle x).1)
    (t : Installed d₀ (d b) x src (i₀+n) j₀ (charge z k))
    (f₀ : ∀ i, Creates i x src (i₀+(o.order i).val))
    (measure : ∀ i, Seen i d₀ (Batch.handle x) (Batch.row x (i₀+(o.order i).val)).1)

include a e c safe m seen valid retain plain binary t st f₀ measure in
theorem layer :
    ∃ D : Ledger F N L, D.Valid (Recover.restore z.split q z.boss P k) (R.hub k) p s ∧
      D.Ranked (Recover.restore z.split q z.boss P k) (R.hub k) ∧
      Installed d₀ D x src i₀ (n+j₀) (p (R.hub k)) := by
  unfold Installed at t ⊢
  rw [Nat.mul_add] at t
  rw [Nat.mul_add]
  refine o.append a e c safe m seen valid retain plain binary st t
    (lines:=fun i => (Batch.row x (i₀+(o.order i).val)).1) measure ?_ ?_
  · intro i
    have g := (f₀ i).first d₀
    rw [Nat.mul_add] at g
    exact g
  intro i
  have g := (f₀ i).second d₀
  rw [Nat.mul_add,Nat.add_assoc] at g
  exact g

end RankedPairs
end Pale
end NR15.Flag.Ordered

