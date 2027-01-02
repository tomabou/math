import NR15.Flag.OrderedBox

/-! The restored box includes the unit as its uniquely lowest element.
Nonunit representatives automatically lie in the spoke space, even
after triangular changes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
  NR15.Tier.Tree NR15.Flag.Pf.Tag.Setting Finset
open scoped Classical
variable {F N H D : Type} [Field F] [Fintype N] [DecidableEq N] [DecidableEq D]
  {Q : H → Tagged F N D} {m t : H} {S T R : Set H}
  {pay : D → ℤ} {own : H → Set D} {w b : ℤ} {stem : H → N}
  {X Y : Channel F N} {B : Finset D}
  {P : Tagged F N D} {M : Channel F N →ₗ[F] Channel F N} {j : N}

open NR15.Tier Submodule
variable {I K : Type} [DecidableEq I] [LinearOrder K]
  {blank i : I} {v : I → N → F} {label : I → Finset D} {rank : I → ℕ}

variable [Finite I] {out : I → Channel F N}

namespace Catalog
variable (h : Catalog F (applyAt P) out label rank)
    (step : Step Q T P M j)
    (lowest : ∀ i k, label i = ∅ → i ≠ k → rank i < rank k)

include h step lowest in
theorem spoke_form (m : label i ≠ ∅) :
    spoke F j (response (coord F j) (out i)) = out i := by
  let U := LinearMap.ker ((spoke F j).comp (response (coord F j)) - LinearMap.id)
  have ok (x : Channel F N) : x ∈ U ↔ spoke F j (response (coord F j) x) = x := by
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.comp_apply,
      LinearMap.id_apply,sub_eq_zero]
  apply (ok _).mp
  refine h.generated (P:=U) {k | label k ≠ ∅} ?_ ?_ m
  · intro k a l t g
    exact (lowest l k g (fun z => t.ne (congrArg rank z.symm))).not_ge t.le
  rintro k z x ⟨_,_,_,u⟩
  exact (ok _).mpr (step.pure u z)

include h step lowest in
theorem restores
    (one : ∀ i, label i = ∅ → out i = 1)
    (indep : LinearIndependent F out)
    (order : Function.Injective rank) :
    ∃ i, label i = ∅ ∧ Box P j i (fun k => response (coord F j) (out k)) label rank := by
  have e : ∃ i, label i = ∅ := by
    by_contra! all
    obtain ⟨_,_,_,z⟩ := step.send (Use.empty T)
    have y : applyAt P ∅ 1 := ⟨_,_,_,(step.blank z) ▸ z⟩
    have t : span F (Set.range out) ≤ LinearMap.ker vac.toLinearMap := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      change vac (out i) = 0
      rw [← h.spoke_form step lowest (nonempty_iff_ne_empty.mp (all i)),vac_spoke]
    have w : vac (1 : Channel F N) = 0 := t (h.full _ _ y)
    exact one_ne_zero ((map_one _).symm.trans w)

  obtain ⟨i,c⟩ := e
  have eq (k) : label k = ∅ ↔ k = i := by
    refine ⟨fun t => by_contradiction fun n => ?_,fun u => u.symm ▸ c⟩
    exact (lowest k i t n).not_ge (lowest i k c (Ne.symm n)).le
  have a : code j i (fun k => response (coord F j) (out k)) = out := by
    funext k
    rw [code]
    split
    next t => subst k; exact (one i c).symm
    next t => exact h.spoke_form step lowest (mt (eq k).mp (Ne.symm t))
  refine ⟨i,c,by rwa [← a] at h,by rwa [← a] at indep,order,
    fun k n => lowest i k c (Ne.symm n),eq,?_,fun _ => response_zero _⟩
  rw [one i c]
  simp [response]

end Catalog
end NR15.Flag.Ordered
