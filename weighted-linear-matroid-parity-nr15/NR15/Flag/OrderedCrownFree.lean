import NR15.Flag.OrderedCrownSize

/-! The physical axis basis expands over the last trial. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Crown
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Root
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
  {Q : H → Tagged F (Fin N) L} {x : Cabinet F}

variable {d : H → Ledger F N L} {X : ∀ i, Fin (d i).n → Fin N → F}
    (stack : Stacked R x P) (valid : Valid d R x Q)
    (display : ∀ i, Shadow.Shows R (evalAt N x.1.1.1.2) (Front.paint N x.1.1) i (d i) (X i))
local notation "salary" => evalAt N (Prod.snd (Prod.fst (Prod.fst (Prod.fst x))))
local notation "tintAt" => Front.paint N (Prod.fst (Prod.fst x))

variable [Fintype H] [DecidableEq H] [Fintype U]
  (c : Calendar A τ f pay (Front.paint N x.1.1) R (evalAt N x.1.1.1.2)
    (Front.piles N x) P Set.univ Q)
include valid c

open Submodule
theorem full : ⊤ ≤ span F (Set.range (coords d R)) := by
  intro v _
  rw [← Hubs.columns v]
  apply sum_mem
  intro i _
  apply Submodule.smul_mem
  let k := R.ofAxis i
  by_cases t : i = R.hub k
  · rw [t]
    exact subset_span ⟨⟨k,none⟩,rfl⟩
  have sub : span F (Set.range (d k).column) ≤ span F (Set.range (coords d R)) := by
    apply span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨k,some j⟩,rfl⟩
  exact sub (Ledger.axis_mem (c.data.saved.shape c.data.odd) c.labels.1.forgetful
    (valid k).1 rfl t)

theorem free : LinearIndependent F (coords d R) :=
  linearIndependent_of_top_le_span_of_card_eq_finrank (full valid c) (by rw [finrank_pi,size valid c,Fintype.card_fin])
end NR15.Flag.Ordered.Crown
