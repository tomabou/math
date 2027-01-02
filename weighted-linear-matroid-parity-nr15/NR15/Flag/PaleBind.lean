import NR15.Flag.PaleLoad

/-! Pass the two-dimensional choices to the ordinary child
substitution theorem, including the stronger total label order. -/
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


variable {path : Fin n → Entry d} {π : ↥(TF.Children z k) → ℕ}
  (order : Function.Injective π)
  (scan : Trace F (Wins π (stamp d)) (top d) path (top d ∘ path) token)

local notation "Parent" => Recover.restore (Peel.split z) q (Peel.boss z) P k
open NR15.Root.Slots

include a e c safe m seen valid order scan in
theorem linked :
    Box Parent (R.hub k) none (extra 0 (top d ∘ path))
      (extra ∅ (sum (named d) ∘ path)) (place n) ∧
    Ranked F (applyAt Parent) (code (R.hub k) none (extra 0 (top d ∘ path)))
      (extra ∅ (sum (named d) ∘ path)) (place n) := by
  have child := boxes seen
  have sub : Children z k ⊆ z.boss ⁻¹' T := by
    intro i u
    change z.boss i ∈ T
    exact (show z.boss i = k from u).symm ▸ m
  let pivot : ↥(Children z k) := ⟨z.hubs.ofAxis (R.hub k),
    (z.belongs _).trans (R.own k)⟩
  have st := step a.saved a.odd c.labels.1.forgetful ((Calendar.panel a e z c).sound safe) m
  have tab := tabulate child pivot st z.L₀ (shear_injective z)
    (A:=contact z) (d:=trial z k) (read_eq z k)
  have t := pull (v:=raw d) (L:=z.L₀) scan (shear_injective z)
  have t₀ := bind child (c.sound (Calendar.lower a c safe)) c.labels.1.account sub st tab (weaker t)
  have t₁ := bind_ranked child (c.sound (Calendar.lower a c safe)) c.labels.1.account sub st tab
    order valid t
  have tag : sum (named d) ∘ extra (unit d) path = extra ∅ (sum (named d) ∘ path) := by
    funext j
    cases j with
    | none => exact (all_blank child (unit d)).mpr rfl
    | some => rfl
  rw [tag,placed] at t₀ t₁
  exact ⟨t₀,t₁⟩
end Pale
end NR15.Flag.Ordered
