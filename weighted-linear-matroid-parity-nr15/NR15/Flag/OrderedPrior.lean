import NR15.Flag.OrderedRevision

/-! Positions seen by a future physical mark agree with the prefix
in the solver even after all simultaneous triangular substitutions. -/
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
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


namespace Ledger
def prior (d : Ledger F N L) (i : Fin d.n) := NR15.Tier.before F d.column id i

theorem prior_eq (d : Ledger F N L) (i : Fin d.n) :
    high F d.slides (place d.n) (some i) = d.prior i := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨_|j,t,rfl⟩
    · exact False.elim (Nat.not_lt_zero _ t)
    change d.n-i.val < d.n-j.val at t
    exact subset_span ⟨j,show j < i by omega,rfl⟩
  apply span_le.mpr
  rintro _ ⟨j,t,rfl⟩
  change j < i at t
  exact subset_span ⟨some j,show d.n-i.val < d.n-j.val by omega,rfl⟩
end Ledger

namespace TF
variable {I : Type} [DecidableEq I] [Fintype I] [DecidableEq F]
    {w : NR15.Root.Flag.Sequence I F}
    {X : Fin w.length → I → F}
    {M : I → Fin N → F}
    {χ u : Fin w.length → ℤ} {label : Fin w.length → Finset L}

open NR15.Tier
theorem Adapt.prior (a : Adapt w X) (i : Fin w.length) :
    priorSpan w i = Tier.before F X id i := by
  have e (v : Fin w.length → I → F) (i : Fin w.length) :
      Tier.before F v id i = high F v (reverse id) i := by
    simp only [Tier.before,high,reverse_lt]
  have b : Switch F (emitted w) X (reverse id) := by
    intro j; rw [← e]; exact a j
  exact (e (emitted w) i).trans ((b.same i).trans (e X i).symm)

theorem Adapt.out (a : Adapt w X) (z : Layer R p s h P) (k : H)
    (i : Index (Wedge.extend M) w) :
    high F (extra 0 (z.L₀ ∘ cols (Wedge.extend M) w)) (aboveRank (rank (Wedge.extend M) w)) (some i) =
      (adjustedLedger z k M w X χ u label).prior i.val := by
  rw [extra_high,← map_high,past,a.prior,← Submodule.map_comp]
  change (Tier.before F X id i.val).map (z.L₀.comp (Wedge.extend M)) =
    Tier.before F (z.L₀.comp (Wedge.extend M) ∘ X) id i.val
  rw [Tier.before,map_span,Set.image_image]
  rfl

end TF
end NR15.Flag.Ordered
