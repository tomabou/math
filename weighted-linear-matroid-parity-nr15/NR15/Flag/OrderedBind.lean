import NR15.Flag.OrderedUnit
import NR15.Flag.OrderedView

/-! Push an arbitrary ordered trial through the shear and restore
the explicit unit. -/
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

variable {c : I → Channel F N} {key : I → K}
  {L : (N → F) →ₗ[F] (N → F)} {x : I → N → F}

variable {B : Type} [Finite B] {src : B → I} {cols : B → N → F}
  {ord : I → I → Prop} {q : B → ℕ}

namespace Raw
variable (h : Raw j blank c v L key)
    (a : Trace F ord v src cols q)
include h a

theorem used_free (i : B) : L (cols i) j = 0 := by
  have p : span F (Set.range v) ≤ LinearMap.ker ((coord F j).comp L) := by
    apply span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact h.free k
  exact p (a.reverse_span i)

theorem traced (last : ∀ t, t ≠ blank → ¬ord t blank) :
    Trace F ord c (extra blank src)
      (extra 1 (((spoke F j).comp L) ∘ cols)) (aboveRank q) := by
  let f := (spoke F j).comp L
  have e : LinearIndependent F (f ∘ cols) := by
    apply LinearIndependent.of_comp (response (coord F j))
    have t : response (coord F j) ∘ (f ∘ cols) = L ∘ cols := by
      funext i
      exact spoke_read _ _ (h.used_free a i)
    rw [t]
    exact a.indep.map' L (LinearMap.ker_eq_bot.mpr h.inj)
  have nz : c blank ∉ span F (Set.range (f ∘ cols)) := by
    have t : span F (Set.range (f ∘ cols)) ≤ LinearMap.ker vac.toLinearMap := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact vac_spoke _ _
    intro u
    have g : vac (c blank) = 0 := t u
    rw [h.empty,map_one] at g
    exact one_ne_zero g

  have p (t) (n : t ≠ blank) : c t = (f ∘ v) t := by
    rw [← h.spoke_eq t n,h.read]
    rfl
  have z : (f ∘ v) blank = 0 := by rw [Function.comp_apply,h.zero,map_zero]
  have t := (a.push f e).add z nz p last
  rwa [h.empty] at t

end Raw
end NR15.Flag.Ordered
