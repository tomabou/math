import NR15.Flag.PaleAgenda
import NR15.Flag.PaleSlots

/-! Pair order extends to a strict priority of children with the
incumbent child in the least position. -/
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

structure RankedPairs (d : ↥(Children z k) → Ledger F N L)
    (b : ↥(Children z k)) (n : ℕ) where
  order : Pair d b ≃ Fin n
  single : Function.Bijective (Pale.post (seed:=unit d) b)

namespace RankedPairs
variable (v : RankedPairs d b n)

def parts : Option (Pair d b) ≃ ↥(Children z k) := Equiv.ofBijective _ v.single
def key := Slots.score v.order ∘ v.parts.symm

theorem value (i : Option (Pair d b)) : v.key (Pale.post b i) = Slots.score v.order i :=
  congrArg _ (v.parts.symm_apply_apply i)

theorem inj : Function.Injective v.key := (Slots.injective v.order).comp v.parts.symm.injective

theorem low (i : ↥(Children z k)) : v.key b ≤ v.key i := by
  rw [show v.key b = 0 from v.value none]
  exact Nat.zero_le _

include v in
theorem unique : Function.Injective (zoneOf (seed:=unit d) (m:=b)) :=
  fun i j e => Option.some.inj (@v.single.1 (some i) (some j) e)

variable {x y : Pair d b → (d b).Slot}

def agenda (p : ∀ q, Picked (stamp d b) (accepts d b) (a₁ q) (a₂ q) (x q) (y q)) :
    Agenda d b v.key (2*n+(d b).n) where
  group i := (Slots.source v.order x y i).1
  old i := (Slots.source v.order x y i).2
  main := Slots.tail n
  left := Slots.head v.order
  right := Slots.next v.order
  byGroup := fun i j h => Slots.goes v.order x y i j (by rw [v.value,v.value] at h;exact h)
  byMain := by
    intro i j h
    simpa [Slots.tail] using h
  precedes := fun q => by simp [Slots.head,Slots.next]
  central := fun i => by rw [Slots.last]
  retain := fun i => by rw [Slots.last]
  early := fun i => by rw [Slots.start]
  late := fun i => by rw [Slots.second]
  all := Slots.all v.order
  chosen := fun i => by rw [Slots.start,Slots.second];exact p i
end RankedPairs
end Pale
end NR15.Flag.Ordered
