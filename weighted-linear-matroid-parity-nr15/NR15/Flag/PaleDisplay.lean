import NR15.Flag.PaleDone
import NR15.Flag.PaleBelow

/-! The old displayed columns survive without resorting. New
white columns are stored exactly. The display itself continues
to avoid the stem. -/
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

variable (unique : Function.Injective (zoneOf (seed:=unit d) (m:=b)))
  (order : Function.Injective π)
  (low : ∀ i, π b ≤ π i)
  (size : n ≤ #(Ledger.arms R k))

namespace Agenda
variable {X : Fin (d b).n → Fin N → F}
    (showing : Shadow.Shows z.hubs (Drain.before R p h) s b.val (d b) X)

def display (g : Agenda d b π n) (X : Fin (d b).n → Fin N → F) (i : Fin n) :=
  if g.group i = none then removeStem F (R.hub k) (extra 0 X (g.old i))
  else top d (g.path i)

include showing in
theorem tail_support (i : Fin (d b).n) :
    X i ∈ zone F (grove R k) :=
  individual (fun t h => (z.belongs t).symm.trans
    ((congrArg z.boss h).trans b.prop)) (showing.here i)

include a e c safe m seen plain retain binary valid unique order low size showing
theorem transfer :
    Shadow.Shows R p s k g.result (g.display X) := by
  have valid := (g.good a e c safe m seen valid retain plain binary unique order low size).1
  have loc (i : Fin n) : top d (g.path i) ∈ zone F (grove R k) :=
    zone_iff.mpr fun _ t => (outside a e c safe m seen _ _ t).1
  have q (j : Fin n) (u : g.group j = none) : ∃ i, j = g.main i := by
    rcases g.all j with v|⟨w,rfl|rfl⟩
    · exact v
    · rw [g.early] at u;cases u
    rw [g.late] at u;cases u

  constructor
  · intro i
    change Fin n at i
    unfold Agenda.display
    split
    next h =>
      obtain ⟨l,rfl⟩ := q _ h
      rw [g.retain]
      apply zone_iff.mpr
      intro j v
      rw [removeStem,bit] at v
      split at v
      · exact zone_iff.mp (tail_support showing l) _ v
      exact (v rfl).elim
    exact loc i
  · intro i
    change Fin n at i
    unfold Agenda.display
    split
    next h =>
      obtain ⟨l,rfl⟩ := q _ h
      change solid s (hue (g.group (g.main l)) (g.old (g.main l))) _
      rw [g.central,g.retain]
      intro j v
      rw [removeStem,bit] at v
      split at v
      · exact showing.hue l j v
      exact (v rfl).elim
    exact valid.hues i
  intro i
  change Fin n at i
  unfold Agenda.display
  split
  next h =>
    obtain ⟨l,rfl⟩ := q _ h
    change Shadow.Below p (rate (g.group (g.main l)) (g.old (g.main l)) - _) _ (top d (g.path (g.main l)))
    rw [g.central,g.retain,g.tail a e c safe m seen retain]
    exact masked (showing.aligned l) (tail_support showing l)
      (by rw [← retain];exact (seen b).pack.free (some l)) a.saved
  exact Shadow.Below.same (valid.prices i)
end Agenda
end Pale
end NR15.Flag.Ordered
