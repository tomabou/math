import NR15.Tier.MarketSlot
/-! The entire allocation (including discarded dummy legs) is
independent. In particular no later compaction can create excess
black dimension. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
namespace Desk
variable (d : Desk F) (α : Passes F σ) (β : SignedTerminal.Solver α)

theorem unit_zero (k : Fin d.n) (m : d.R.ofAxis k ∉ others d.R d.f)
    (j : Fin d.n) (b : j ≠ k) : d.entire α β j k = 0 := by
  by_cases u : d.R.ofAxis j ∈ others d.R d.f
  · by_contra t
    exact m ((d.within α β j k t).symm ▸ u)
  rw [d.is_unit α β _ u]
  simp [axis,Ne.symm b]

theorem cell_sum (i : d.J) (x : Axis (d.box i)) (a : Fin d.n → F) :
    (∑ y : d.Y α β i, a (d.slot α β i y) * d.localVector α β i y x) =
      ∑ k : Fin d.n, a k * d.entire α β k (d.lift i x) := by
  apply Fintype.sum_of_injective _ (d.slot_inj α β i)
  · intro j m
    have b : d.entire α β j (d.lift i x) = 0 := by
      by_contra t
      apply m
      apply (d.slots α β i j).mpr
      exact (d.within α β j _ t).symm.trans (((d.part i).axis _).mp ⟨x,rfl⟩)
    rw [b,mul_zero]
  intro y
  rw [d.is_slot,d.lift_value]

theorem independent : LinearIndependent F (d.entire α β) := by
  rw [Fintype.linearIndependent_iff]
  intro a e k
  by_cases m : d.R.ofAxis k ∈ others d.R d.f
  · obtain ⟨⟨i,y⟩,rfl⟩ := (d.codes α β k).mpr m
    have h : LinearIndependent F (d.localVector α β i) := by
      have v := Market.independent (d.result α β i)
      unfold localVector box data Y outcome
      dsimp only [localize] at v
      exact v
    refine Fintype.linearIndependent_iff.mp h (a ∘ d.slot α β i) ?_ y
    funext x
    simp only [Finset.sum_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,d.cell_sum]
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun e (d.lift i x)
  have y := congrFun e k
  simp only [Finset.sum_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul] at y
  rwa [sum_eq_single k (fun j _ n => by rw [d.unit_zero α β k m j n,mul_zero]) (by simp),
    d.is_unit α β k m,show axis F k k = 1 by simp [axis],mul_one] at y

end Desk
end NR15.Tier.Market
