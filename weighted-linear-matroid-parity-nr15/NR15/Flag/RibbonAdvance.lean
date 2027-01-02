import NR15.Flag.RibbonPrior
/-! The restriction of any true retiring label controls the
input-prefix status on the pale run. -/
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


open NR15.Flag.Pf.Tag.Setting
namespace Agenda


local notation "own₀" => (Drain.owners z.hubs τ f)
local notation "P₀" => (Drain.before R p h)
local notation "len₀" => ((Prod.fst (h (R.hub k)) : ℕ) : ℤ)
variable {B : Finset L}
    (marked : markedOn (Drain.owners z.hubs τ f) B b.val)
    (live : Drain.active R h k)
    (x : Leg (Recover.restore z.split q z.boss P) R.hub k B)
    (y : Leg q z.hubs.hub b.val (partID (Drain.owners z.hubs τ f) B b.val))

theorem available (m : k ∈ T) : b.val ∈ z.boss ⁻¹' T := by
  change z.boss b.val ∈ T
  rw [show z.boss b.val = k from b.prop]
  exact m

include a e c safe m seen retain marked
include plain binary unique order low size in
theorem advance (i : Fin (d b).n) :
    Leg.earlier ((d b).prior i) y → Leg.earlier (g.result.prior (g.main i)) x := by
  have p := g.traces a e c safe m seen retain plain binary unique order low size
  obtain ⟨j,n⟩ := Function.ne_iff.mp (Ledger.Valid.nonzero (R:=z.hubs) (Q:=q) (seen b) i)
  obtain ⟨o,u⟩ := location c seen b (some i) j n
  have u₀ : j ≠ R.hub k := by rwa [← retain]
  obtain ⟨y₁,d',_,p₁⟩ := NR15.Flag.Pf.Tag.Setting.take
    (width:=0) (hit:=False) a.saved a.odd c.labels.1.forgetful
    ((Calendar.panel a e z c).sound safe) m (c.sound (Calendar.lower a c safe)) c.labels.1.account
    (deck (boxes seen)) (Ordered.split (unit d) b) b.prop o u₀ u marked
    (g.room p i) (fun h => h.elim) x
  rw [(c.unique (available m)).allEq y₁ y] at p₁
  intro h
  obtain ⟨v,v₀,e⟩ := p₁.keep ((g.room_input p i) h)
  rw [Leg.earlier,← e]
  exact v₀

include live in
theorem stable
    (cost : (marks (Children z k) own₀ B b.val).card = 0) :
    Price.weight p x + len₀ = Price.weight P₀ y := by
  obtain ⟨y₁,t⟩ := Price.charge (d:=0) (hit:=False) a.saved a.odd c.labels.1.forgetful
    x ((Calendar.panel a e z c).sound safe) m (c.sound (Calendar.lower a c safe)) c.labels.1.account
    (deck (boxes seen)) (Ordered.split (unit d) b) b.prop live marked 0 (fun h => h.elim)
  have w := t.move cost
  rw [(c.unique (available m)).allEq y₁ y,retain] at w
  unfold Price.Move at w
  omega

end Agenda
end Pale
end NR15.Flag.Ordered

