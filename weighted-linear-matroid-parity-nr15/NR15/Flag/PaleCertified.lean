import NR15.Flag.PaleHigher

/-! The local sparse plan yields the ordinary saturating lemma. -/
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

include a e c safe m seen plain retain binary unique order low size
theorem Agenda.traces : Trace F (Wins π (stamp d)) (top d) g.path (top d ∘ g.path) token := by
  have cover (x : Entry d) (u : top d x ≠ 0) : ∃ q i, x = origin q i := by
    rcases sparse c seen retain plain binary x u with ⟨p,_⟩ | ⟨t,p,_⟩
    · exact ⟨none,_,p⟩
    exact ⟨some t,_,p⟩
  exact Pale.traces (blocks:=g.group) (picks:=g.old) a e c safe m seen order unique low cover
    ⟨ordered _,fun i j h => Pale.earlier.mpr (g.byGroup _ _ h),
      g.spans a e c safe m seen retain plain binary,
      g.earlier a e c safe m seen retain plain binary⟩ size

include valid in
theorem Agenda.certified (χ u : Fin n → ℤ)
    (paint : ∀ i, solid s (χ i) (top d (g.path i)))
    (price : ∀ i, solid p (u i) (top d (g.path i))) :
    let y := chooseLedger d g.path χ u
    y.Valid (Recover.restore z.split q z.boss P k) (R.hub k) p s ∧
      y.Ranked (Recover.restore z.split q z.boss P k) (R.hub k) := by
  have t := g.traces a e c safe m seen retain plain binary unique order low size
  have z := linked a e c safe m seen valid order t
  exact ⟨⟨z.1,paint,price⟩,z.2⟩
end Pale
end NR15.Flag.Ordered
