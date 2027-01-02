import NR15.Flag.PaleObserve
import NR15.Flag.PaleResult

/-! Link a single emitted numerical triple to the logical column,
the old arm's support and its pivot-normalized rate. -/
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
variable {d₀ : Ledger F N L} {x : Counter.Handle} {y : Counter.Lines F}
    {C : ℕ → Fin N → F} {V : ℕ → Finset L} {r : Mem ℤ} {p₀ q₀ : ℤ}
    {k₀ m₀ : ℕ}
    (st : Stores d₀ x.1)
    (t : Fringe.Shape d₀ (d b) k₀ m₀ C V r p₀ q₀)
    {u₀ : Pair d b}


structure Writes (d₀ : Ledger F N L) (u : Pair d b) (j : ℕ)
    (w : Emitted F) (C : ℕ → Fin N → F) (V : ℕ → Finset L) (r : Mem ℤ) : Prop where
  column : C j = w.2.1 • hi u - w.2.2 • lo u
  marks : V j = Counter.labels d₀ w.1 ∪ named d (zoneOf u) (Pale.pick u)
  price : r j = (if w.2.1 = 0 then wages d ⟨zoneOf u,none⟩ else wages d (address d u.val))
    + charge z k

namespace Agenda

variable (v : g.result.Valid (Recover.restore z.split q z.boss P k) (R.hub k) p s)
include a e c safe m seen retain plain binary t v

theorem fresh_result (i : Fin n) {u : Pair d b} (j : ℕ) (r₀ : g.group i = some u)
    (w : Writes d₀ u j (RankedPairs.packet (stamp d b) u (g.old i)) C V r) :
    g.result.column i = C j ∧ g.result.marks i = V j ∧
    g.result.tint i = -1 ∧ g.result.price i = r j - p (R.hub k) := by
  obtain ⟨f,l,h,y⟩ := g.pair_result a e c safe m seen retain plain i u r₀
  have t₁ := Ledger.Valid.nonzero (R:=R) (Q:=Recover.restore z.split q z.boss P) v i
  have a₁ := eligible a e c safe m seen retain plain binary u (g.old i)
    (f ▸ t₁)
  have c₁ := Counter.recorded t (g.old i) a₁
  refine ⟨f.trans w.column.symm,?_,h,?_⟩
  · rw [l,w.marks]
    exact congrArg (· ∪ named d (zoneOf u) (Pale.pick u)) c₁.symm
  rw [y,w.price]
  rfl

end Agenda
end Pale
end NR15.Flag.Ordered

