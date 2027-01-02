import NR15.Flag.PaleTwin
import NR15.Flag.PalePairSpec

/-! The two recorded positions of each new pair and the preserved
old-arm suffix certify a stable sort. -/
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

def accepts (d : ↥(Children z k) → Ledger F N L) (b : ↥(Children z k)) (i : (d b).Slot) :=
  i = unit d b ∨ pigment d b i = 1

def a₁ (u : Pair d b) (j : (d b).Slot) := row u j (lo u)
def a₂ (u : Pair d b) (j : (d b).Slot) := row u j (hi u)

structure Agenda (d : ↥(Children z k) → Ledger F N L) (b : ↥(Children z k))
    (π : ↥(Children z k) → ℕ) (n : ℕ) where
  group : Fin n → Option (Pair d b)
  old : Fin n → (d b).Slot
  main : Fin (d b).n → Fin n
  left : Pair d b → Fin n
  right : Pair d b → Fin n
  byGroup : ∀ i j, π (Pale.post b (group i)) < π (Pale.post b (group j)) → j < i
  byMain : StrictMono main
  precedes : ∀ q, left q < right q
  central : ∀ i, group (main i) = none
  retain : ∀ i, old (main i) = some i
  early : ∀ q, group (left q) = some q
  late : ∀ q, group (right q) = some q
  all : ∀ j, (∃ i, j = main i) ∨ ∃ q, j = left q ∨ j = right q
  chosen : ∀ q, Picked (stamp d b) (accepts d b) (a₁ q) (a₂ q) (old (left q)) (old (right q))
end Pale
end NR15.Flag.Ordered
