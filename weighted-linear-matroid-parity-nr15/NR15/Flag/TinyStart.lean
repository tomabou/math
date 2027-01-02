import NR15.Flag.TinyValid
import NR15.Flag.OrderedShows

/-! A two-axis branch can be read exactly once, without replaying
any of the events below the first wide branch. -/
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


namespace Duplex
variable {j : Fin N} {d : L} {Y : Channel F (Fin N)} {B : Finset L}
    [Fintype U] (c : Calendar A τ f pay s R p h P T Q)
    (u : Safe Q T) (m : k ∈ T) (a : Paired R k i) (w : τ.name i = f d)


open Ledger
variable [Fintype L]
include c a m w u in
theorem start :
    let g := initial F p s d i
    g.Valid (Q k) (R.hub k) p s ∧
    g.Ranked (Q k) (R.hub k) ∧ Shadow.Shows R p s k g g.column := by
  have v := valid c u m a w
  refine ⟨v,⟨fun l => (Fintype.equivFin L l).val,Fin.val_injective.comp
    (Fintype.equivFin L).injective,?_⟩,
    Shadow.shows_exact (c.data.saved.shape c.data.odd) c.labels.1.forgetful v⟩
  intro j B y l h
  apply v.pack.terms.strict _ _ _ l
  obtain ⟨t,b,_⟩ := h
  obtain ⟨r,n⟩ := mem_sdiff.mp b
  obtain ⟨Y,g⟩ := v.pack.terms.actual j
  rcases single c m a w l with p|p
  · simp [p] at r
  rcases single c m a w g with z|z
  · exact ⟨z.symm ▸ empty_subset _,fun q => n (q r)⟩
  exact False.elim (n ((z.trans p.symm).symm ▸ r))

end Duplex
end NR15.Flag.Ordered
