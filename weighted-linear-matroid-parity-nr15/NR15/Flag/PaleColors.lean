import NR15.Flag.PaleCertified

/-! The numerical price of a new arm is read from any nonzero
coefficient of its two-coordinate column. -/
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

local notation "p₀" => Drain.before R p h

theorem color_two {s : Fin N → ℤ} {u v : Fin N → F} {t r : ℤ} {a b : F}
    (p : solid s t u) (q : solid s r v) (m : mono s (twin u v a b))
    (g : ∃ j, u j = 0 ∧ v j ≠ 0) :
    solid s (if a = 0 then t else r) (twin u v a b) := by
  split
  next e =>
    intro j h
    exact p j (by_contradiction fun l => h (by simp [twin,e,not_ne_iff.mp l]))
  next e =>
    obtain ⟨i,z,k⟩ := g
    obtain ⟨x,m⟩ := m
    have h : twin u v a b i ≠ 0 := by simp [twin,z,k,e]
    rw [← q i k,m i h]
    exact m

include c seen in
theorem branch : ∀ u : Pair d b, ∃ i, lo u i = 0 ∧ hi u i ≠ 0 := by
  intro u
  have n : hi u ≠ 0 := by
    rcases u with ⟨⟨j,⟨_|r,t⟩⟩,v⟩
    · exact (t rfl).elim
    exact Ledger.Valid.nonzero (R:=z.hubs) (Q:=q) (seen j) r
  obtain ⟨i,g⟩ := Function.ne_iff.mp n
  exact ⟨i,Pi.single_eq_of_ne (location c seen u.val.1 u.val.2.val i g).2 _,g⟩

include seen in
theorem single_price (x : Entry d) : mono p₀ (top d x) := by
  have t (i : All (unit d)) : mono p₀ (vector (unit d) (faces d) i) :=
    (seen i.1).priced _ i.2.prop
  obtain ⟨r,y⟩ := Ordered.grade (stem:=z.hubs.hub) t (select (unit d) x)
    (price_trial z k) (price_contact z)
  exact ⟨r,y.through (price_shear z)⟩
end Pale
end NR15.Flag.Ordered
