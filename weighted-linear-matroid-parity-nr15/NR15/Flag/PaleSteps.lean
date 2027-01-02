import NR15.Flag.PalePrefix

/-! A whole layer is appended using only the core measurements.
This also handles a layer with no new arms and a nonzero price shift. -/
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
    (t : Fringe.Shape d₀ (d b) (k₀ + 2*n) m₀ C V r p₀ (charge z k))
    {u₀ : Pair d b}

namespace RankedPairs
variable (o : RankedPairs d b n)
    {lines : Pair d b → Counter.Lines F}
    (row : ∀ i, Seen i d₀ x (lines i))
    (left : ∀ i, Writes d₀ i (k₀ + 2*(o.order i).val)
      (Counter.emit (Counter.ready x,lines i)).1 C V r)
    (right : ∀ i, Writes d₀ i (k₀ + (2*(o.order i).val+1))
      (Counter.emit (Counter.ready x,lines i)).2 C V r)

local notation "y₀" => fun i => Counter.material (Counter.ready x, lines i)


include a e c safe m seen valid retain plain binary t left right st row in
theorem append :
    ∃ D : Ledger F N L, D.Valid (Recover.restore z.split q z.boss P k) (R.hub k) p s ∧
      D.Ranked (Recover.restore z.split q z.boss P k) (R.hub k) ∧
      Fringe.Shape d₀ D k₀ (2*n+m₀) C V r p₀ (p (R.hub k)) := by
  obtain ⟨w,u⟩ := o.realize retain (names:=stamp d b)
    (x:=fun i => Counter.material (Counter.ready x,lines i))
    (fun i => Seen.display retain st t (row i))
  have h := w.good a e c safe m seen valid retain plain binary o.unique o.inj o.low (bound c seen o)
  have g := o.prefix_shape a e c safe m seen retain plain binary t left right u h.1
  exact ⟨_,h.1,h.2,t.extend g⟩

end RankedPairs
end Pale
end NR15.Flag.Ordered

