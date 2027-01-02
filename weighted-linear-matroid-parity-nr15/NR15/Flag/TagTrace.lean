import NR15.Flag.TagChoice
import NR15.Flag.TagBatch

/-! Each parent reading charges at most one child tree to each
child part. A binary leaf costs two units and needs no reserve. -/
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


open Pf.Tag.Setting
namespace TF
variable [Fintype L] [DecidableEq F]
    (d : ↥(TF.Children z k) → Ledger F N L) (b : ↥(TF.Children z k))

variable {d b}

open NR15.Root.Flag Wires
variable {a : ∀ i, (d i).Slot} {B : Finset (Cells d)}
    (u : pins (post d) (address d) (select (unit d) a) = B)

include u
theorem trace_bound (K : ↥(TF.Children z k) → ℕ) :
    2 + ∑ i ∈ touched (post d) B, (2 + K i.1) ≤
    2 + 2 * B.card + ∑ i, K i := by
  let V := touched (post d) B
  have h : V.card ≤ B.card := card_filter_le _ _
  have e : ∑ i ∈ V, K i.1 ≤ ∑ i, K i := by
    have m := sum_image (f:=K) (owner_unique u)
    change ∑ i ∈ V, K (usedChild i) ≤ _
    rw [← m]
    exact sum_le_sum_of_subset (subset_univ _)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
  unfold V at e h
  omega

theorem mass_label (f : L → ℕ) :
    (touched (post d) B).biUnion (fun i => (tagsOf i).image f) =
      (sum (named d) a).image f := by
  rw [← tags u]
  ext l
  simp only [mem_biUnion,mem_image]
  constructor
  · rintro ⟨i,p,x,q,rfl⟩
    exact ⟨x,⟨i,p,q⟩,rfl⟩
  rintro ⟨x,⟨i,p,q⟩,rfl⟩
  exact ⟨i,p,x,q,rfl⟩

end TF
end NR15.Flag.Ordered
