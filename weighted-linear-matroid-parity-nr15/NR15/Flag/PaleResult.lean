import NR15.Flag.PaleComplete

/-! Exact rank, labels and normalized prices of a single
uncompressed addition. -/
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




def charge (z : Layer R p s h P) (k : H) :=
  Drain.before R p h (R.hub k)

theorem shift (z : Layer R p s h P) (k : H) : charge z k = p (R.hub k) - (h (R.hub k)).1 := by
  simp [charge,Drain.before,Wedge.home,R.own,adjust,sub_eq_add_neg]

theorem none_mark (i : ↥(Children z k)) : named d i (unit d i) = ∅ := rfl

namespace Agenda
include a e c safe m seen retain

theorem old_result (i : Fin (d b).n) :
    g.result.column (g.main i) = (d b).column i ∧
    g.result.marks (g.main i) = (d b).marks i ∧
    g.result.tint (g.main i) = (d b).tint i ∧
    g.result.price (g.main i) = (d b).price i + charge z k - p (R.hub k) := by
  refine ⟨g.tail a e c safe m seen retain i,?_,?_,?_⟩
  · change sum (named d) (g.path (g.main i)) = _
    rw [g.origin_at,g.central,g.retain,label_old none_mark]
    rfl
  · change hue (g.group (g.main i)) (g.old (g.main i)) = _
    rw [g.central,g.retain]; rfl
  change rate (g.group (g.main i)) (g.old (g.main i)) - _ = _
  rw [g.central,g.retain,shift]
  change (d b).price i - (h (R.hub k)).1 = _
  omega

include plain
theorem pair_result (i : Fin n) (u : Pair d b) (v : g.group i = some u) :
    g.result.column i = col (lo u) (hi u) (a₁ u) (a₂ u) (g.old i) ∧
    g.result.marks i = (d b).issues (g.old i) ∪ (named d (zoneOf u) (pick u)) ∧
    g.result.tint i = -1 ∧
    g.result.price i = rate (some u) (g.old i) + charge z k - p (R.hub k) := by
  refine ⟨?_,?_,?_,?_⟩
  · change top d (g.path i) = _
    rw [g.origin_at,v,Pale.side a e c safe m seen retain plain]
    rfl
  · change sum (named d) (g.path i) = _
    rw [g.origin_at,v,label_new none_mark]
    rfl
  · change hue (g.group i) (g.old i) = _
    rw [v]; rfl
  change rate (g.group i) (g.old i) - _ = _
  rw [v,shift]
  omega
end Agenda
end Pale
end NR15.Flag.Ordered

