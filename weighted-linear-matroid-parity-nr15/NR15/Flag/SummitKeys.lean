import NR15.Flag.SummitSlots

/-! Recover the numerical dictionary using disjointness and
completeness of the ordered ledgers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Summit
open NR53 NR53.Phys NR53.Phys.Bands NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front NR53.Skew NR53.Skew.Hubs NR53.Packing Finset Matrix Module
open NR15.Root.Tags NR15.Tier.Tree NR15.Run NR15.Tier NR15.Root
open Numerical Course Sight
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N m : ℕ}
  {x : Cabinet F} {M : Fold.Panel F} {y : Publication F N (Fin m)}
  {K : Type} {τ : Reprice.Task K N} {f : (Fin m) → K}
  {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} (r : Profile M x τ f)
  {ξ : Fold.Slot x → BasisAt F N} {γ : Fold.Slot x → TagAt N} {ψ : BasisAt F N}
  {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
  {δ : ℝ} (pos : 0 < δ) {z : Course.State F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)} {Q : H → Tagged F (Fin N) (Fin m)}
  (stack : Stacked R x P)
  [Fintype U] [Fintype H] [DecidableEq H]
  (q : Calendar A τ f pay (Front.paint N x.1.1) R (evalAt N x.1.1.1.2) (piles N x) P Set.univ Q)
  (safe : Safe Q Set.univ)
  (eq : ∀ i, y 0 i = Q (R.ofAxis i))
  (done : Course.Finished r.sound M y (Front.paint N x.1.1) (Course.count N) z ξ γ ψ)
  {d : H → Ledger F N (Fin m)} {θ : ∀ l, (d l).Slot → Fin N}
  (g : ∀ l, Vault.Registered x y (Front.paint N x.1.1) M z ψ (R.hub l) (d l) (θ l))
local notation "v₁" => load M z N (Level.count x)
local notation "s₁" => Front.paint N (Prod.fst (Prod.fst x))


include r stack g eq q
theorem total : DNS.names (addr θ) = range N := by
  apply eq_of_subset_of_card_le
  · rintro a t
    obtain ⟨i,_,rfl⟩ := mem_image.mp t
    exact mem_range.mpr (θ i.1 i.2).isLt
  rw [DNS.names,card_image_of_injective _ (unique stack g),card_univ,card_range,
      Crown.size (ledger r stack eq g) q]

theorem keys :
    (panel (v₁)).Keys (addr θ) univ (Crown.owner d) (Crown.ink d R (s₁)) := by
  refine ⟨unique stack g,?_,?_,?_,?_⟩
  · rw [total r stack q eq g]
    exact Palette.listed_series N
  · intro i
    rw [shade g]
    exact tab_in false (fun l => decide (l < Level.count x)) (θ i.1 i.2).isLt
  · intro i
    change Vault.boss M (θ i.1 i.2).val = (θ i.1 none).val
    rw [Vault.axis_name r,(g _).pivot]
    exact ((g i.1).inside i.2).2
  · intro i
    change decide (_+1 ≠ (0:ℕ)) = true ↔ _
    simp

end NR15.Flag.Ordered.Bottom.Pass.Summit
