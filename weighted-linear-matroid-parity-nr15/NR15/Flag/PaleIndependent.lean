import NR15.Flag.PaleLoad

/-! Completeness and the known physical arm count imply that
every retained term is a new dimension. -/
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

include a e c safe m seen in
theorem independent (full : span F (Set.range (top d)) ≤ span F (Set.range (top d ∘ path)))
    (size : n ≤ #(Ledger.arms R k)) :
    LinearIndependent F (top d ∘ path) := by
  let G := {i | R.ofAxis i = k ∧ i ≠ R.hub k}
  have sub : zone F G ≤ span F (Set.range (top d ∘ path)) := by
    apply TF.zone_le
    intro i r
    exact full (covers a e c safe m seen i r.1 r.2)
  have low : n ≤ finrank F (zone F G) := by
    rw [Ledger.dim]
    exact size
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  rw [Set.finrank]
  refine le_antisymm ?_ (finrank_range_le_card _)
  rw [Fintype.card_fin]
  exact low.trans (Submodule.finrank_mono sub)
end Pale
end NR15.Flag.Ordered
