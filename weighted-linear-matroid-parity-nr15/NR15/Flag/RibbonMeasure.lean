import NR15.Flag.RibbonAppend
import NR15.Flag.RibbonLoose
/-! Exact numerical equations for reading a fresh white pair
from contacts against the topmost shadow. -/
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
    (t : Fringe.Shape d₀ (d b) k₀ m₀ C V r p₀ (charge z k))
    {u₀ : Pair d b}



variable {V₀ : Type} [AddCommGroup V₀] [Module F V₀] {B : Wedge.Form F V₀}
  {E : (Fin N → F) →ₗ[F] V₀}
  (remote : Shadow.Remote B E z.hubs) (clean : NoInside R D.B)
  {W : Fin d₀.n → V₀}

def priceInside (d : Ledger F N L) (i : Fin d.n) (l r : ℤ) :=
  d.price i + l - r

def onProbe (B : Wedge.Form F V₀) (v w : V₀) (t r : ℤ) :=
  if t + r = 0 then B.val v w else 0

def Lifts (z : Layer R p s h P) (b : ↥(Children z k)) (d₀ : Ledger F N L)
    (p₀ : ℤ) (W : Fin d₀.n → V₀) (E : (Fin N → F) →ₗ[F] V₀) :=
  ∀ j, ∃ l : Fin N → F, l ∈ zone F (grove z.hubs b.val) ∧
    Shadow.Below (Drain.before R p h) (priceInside d₀ j p₀ (charge z k)) l (d₀.column j) ∧
    (E.comp (Shadow.back z)) l = W j

structure Measured (B : Wedge.Form F V₀) (d₀ : Ledger F N L)
    (p₀ q₀ : ℤ) (W : Fin d₀.n → V₀) (x : Counter.Handle) (y : Counter.Lines F)
    (v₁ v₂ : V₀) (t₁ t₂ : ℤ) : Prop where
  read : ∀ j : Fin d₀.n, d₀.tint j = 1 →
    let k := slotOf d₀ x (some j)
    let t := priceInside d₀ j p₀ q₀
    y.1 k = 0 ∧ y.2.1.2 k = onProbe B (W j) v₁ t t₁ ∧
    y.2.2.2 k = onProbe B (W j) v₂ t t₂

variable (lift : Lifts z b d₀ p₀ W E)

include c seen retain clean remote t lift in
theorem Measured.project
    (head₁ : y.2.1.1 = trial z k (lo u₀))
    (head₂ : y.2.2.1 = trial z k (hi u₀))
    (read : Measured B d₀ p₀ (charge z k) W x y (E (lo u₀)) (E (hi u₀))
      (wages d ⟨zoneOf u₀,none⟩) (wages d (address d u₀.val))) :
    Projected u₀ x y := by
  refine ⟨head₁,head₂,?_⟩
  rintro (_|i) col v
  · exact (v rfl).elim
  obtain ⟨j,hj,ok⟩ := t.tint i (col.resolve_left v)
  have a := (t.right i j hj).1
  have aq : slotOf (d b) x (some i) = slotOf d₀ x (some j) := by
    rw [slotOf,slotOf,place,place,hj,t.size,Nat.add_sub_add_left]
  have free : d₀.column j (R.hub k) = 0 := by
    rw [← a,← retain]
    exact (seen b).pack.free (some i)
  obtain ⟨X,m,e,u⟩ := lift j
  have n : b.val ≠ (zoneOf u₀).val := fun t => other u₀ (Subtype.ext t.symm)
  have Z (w : Fin N → F) (r : ℤ) (q : w ∈ zone F (grove z.hubs (zoneOf u₀).val))
      (p₁ : solid (Drain.before R p h) r w) :
      row u₀ (some i) w =
        onProbe B (W j) (E w) (priceInside d₀ j p₀ (charge z k)) r := by
    rw [row,ite_eq_right v,← u]
    change (contact z).val ((d b).column i) w -
      trial z k ((d b).column i) * _ = _
    rw [a]
    exact Shadow.projected e free retain b.prop (zoneOf u₀).prop n clean remote m q p₁
  rw [aq,a₁,a₂,Z (lo u₀) (wages d ⟨zoneOf u₀,none⟩) (atom (z.hubs.own _)) (TF.rates seen _)]
  rw [Z (hi u₀) (wages d (address d u₀.val)) (zone_iff.mpr
    (fun _ m => (location c seen (zoneOf u₀) (pick u₀) _ m).1)) (by
      rcases u₀ with ⟨⟨j,⟨_|r,t⟩⟩,v⟩
      · exact (t rfl).elim
      exact (seen j).prices r)]
  exact read.read j ok

end Pale
end NR15.Flag.Ordered

