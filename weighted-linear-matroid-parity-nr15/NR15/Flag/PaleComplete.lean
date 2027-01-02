import NR15.Flag.PaleDisplay
import NR15.Flag.PaleExtract
import NR15.Flag.PaleCount
import NR15.Flag.PaleLabels

/-! Static interface of a white attachment. The only numerical
searches are the determining scans for each fresh pair. -/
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

namespace RankedPairs
variable (v : RankedPairs d b n)
  {names : (d b).Slot → ℕ} {x : Pair d b → Contacts F}
  (record : ∀ q, Display q names (x q))

def packet (names : (d b).Slot → ℕ) (q : Pair d b) (i : (d b).Slot) : Emitted F :=
  (names i,a₁ q i,a₂ q i)

structure Realized (v : RankedPairs d b n)
    (names : (d b).Slot → ℕ) (x : Pair d b → Contacts F)
    (g : Agenda d b v.key (2*n+(d b).n)) : Prop where
  old : ∀ i, g.main i = Slots.tail n i
  first : ∀ i, g.left i = Slots.head v.order i
  last : ∀ i, g.right i = Slots.next v.order i
  emitted : ∀ i, Contacts.records (x i) =
    (packet names i (g.old (g.left i)),packet names i (g.old (g.right i)))

include record retain
theorem realize : ∃ g, Realized v names x g := by
  choose i j l r e p using fun q => Contacts.readout (Display.sparse retain q (record q))
  refine ⟨v.agenda p,fun _ => rfl,fun _ => rfl,fun _ => rfl,?_⟩
  intro q
  rw [e]
  simp only [agenda,Slots.start,Slots.second,packet]

variable {X : Fin (d b).n → Fin N → F}
    (showing : Shadow.Shows z.hubs (Drain.before R p h) s b.val (d b) X)

include a e c safe m seen plain binary valid showing
theorem complete :
    ∃ g, Realized v names x g ∧
      g.result.Valid (Recover.restore z.split q z.boss P k) (R.hub k) p s ∧
      g.result.Ranked (Recover.restore z.split q z.boss P k) (R.hub k) ∧
      Shadow.Shows R p s k g.result (g.display X) := by
  obtain ⟨g,w⟩ := v.realize retain record
  have size := bound c seen v
  have u := g.good a e c safe m seen valid retain plain binary v.unique v.inj v.low size
  exact ⟨g,w,u.1,u.2,g.transfer a e c safe m seen valid retain plain binary
    v.unique v.inj v.low size showing⟩
end RankedPairs
end Pale
end NR15.Flag.Ordered
