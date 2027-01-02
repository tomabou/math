import NR15.Flag.PaleDirect
import NR15.Flag.PaleTotal

/-! Every group covers all its candidates. -/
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

theorem empty (d : ↥(TF.Children z k) → Ledger F N L)
    (b : ↥(TF.Children z k)) :
    top d (Pale.index (unit d) b none none) = 0 := by
  have t : (none : (d b).Slot) = unit d b := rfl
  rw [top,Function.comp_apply,raw,Pale.index,merge,dite_eq_left t,light_side]
  have u : Pf.Tag.Setting.used z.hubs.hub (wings (unit d) (faces d) b)
      (tag (unit d) b none) = 1 := by simp [Pf.Tag.Setting.used,product,tag,choices]
  rw [u]
  simp [NR15.Tier.Tree.test,response]

include a e c safe m seen retain plain binary
theorem Agenda.spans (u : Option (Pair d b)) (j : (d b).Slot) :
    top d (origin u j) ∈ span F ((top d ∘ g.path) '' {i | g.group i = u}) := by
  cases u with
  | none =>
    cases j with
    | none => rw [Pale.empty]; exact zero_mem _
    | some j =>
      refine subset_span ⟨g.main j,g.central j,?_⟩
      rw [Function.comp_apply,g.origin_at,g.central,g.retain]
  | some u =>
    rw [Pale.side a e c safe m seen retain plain]
    apply (g.chosen u).all (eligible a e c safe m seen retain plain binary u)
    · exact subset_span ⟨g.left u,g.early u,g.first a e c safe m seen retain plain u⟩
    exact subset_span ⟨g.right u,g.late u,g.second a e c safe m seen retain plain u⟩
end Pale
end NR15.Flag.Ordered
