import NR15.Tier.MixBlack
/-! The blank always has score zero. All remaining scores are strictly
positive, including at a black-mass zero star. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
open NR15.Flag.Ordered NR15.Root
namespace Hybrid
variable (b : Hybrid F) (α : Passes F σ) (β : SignedTerminal.Solver α)


theorem raw_unit (k : Fin b.n) (h : b.a.d.R.ofAxis k ∉ others b.a.d.R b.a.d.f) :
    Mixed.Raw b.Big k := by
  intro j _ t
  exact (h (t.symm ▸ j.property)).elim

theorem raw_pivot (i : b.J) : Mixed.Raw b.Big (pivot i) := by
  intro j _ t
  exact congrArg b.a.d.R.hub ((b.a.d.R.own i.val).symm.trans t)

theorem raw_small {i : b.J} (h : b.a.Small i) (k : Fin b.n) (p : b.a.d.R.ofAxis k = i.val) :
    Mixed.Raw b.Big k := by
  intro j g e
  have : i = j := Subtype.ext (p.symm.trans e)
  subst j
  exact (g h).elim

theorem small_card {i : b.J} (h : b.a.Small i) (y : b.Y α β i) :
    b.rank α β i y = (b.labels α β i y).card := by
  have g : ¬b.Big i := fun e => e h
  rw [rank,labels,dite_eq_right g,dite_eq_right g]
  rfl

theorem place_inj (n : ℕ) : Function.Injective (place n) := by
  rintro (_|i) (_|j) e
  · rfl
  · simp only [place] at e
    omega
  · simp only [place] at e
    omega
  simp only [place] at e
  exact congrArg some (Fin.ext (by omega))

theorem big_rank {i : b.J} (g : b.Big i) : Function.Injective (b.rank α β i) := by
  rw [rank,dite_eq_left g]
  exact (place_inj _).comp (switch α β g).injective

theorem zero (i : b.J) : b.rank α β i (b.o α β i) = 0 := by
  by_cases g : b.Big i
  · rw [rank,o,dite_eq_left g,dite_eq_left g,Function.comp_apply,Equiv.apply_symm_apply]
    rfl
  rw [b.small_card α β (not_not.mp g), (b.empty α β i _).mpr rfl,card_empty]

theorem rank_iff (i : b.J) (y : b.Y α β i) : b.rank α β i y = 0 ↔ b.o α β i = y := by
  constructor
  · intro e
    by_contra t
    have := (b.chosen α β).first i y t
    omega
  rintro rfl
  exact b.zero α β i

theorem grade_slot (i : b.J) (y : b.Y α β i) :
    Blend.grade (b.blend α β) (b.slot α β i y).val = b.rank α β i y := by
  rw [Blend.grade]
  by_cases g : b.Big i
  · rw [ite_eq_right (mt (b.on_slot α β i y).mp g),rank,dite_eq_left g,Function.comp_apply]
    change Mixed.rank b.w (b.a.d.slot α β i y).val = _
    rw [← switched α β g y]
    cases switch α β g y with
    | none => exact (b.shown.raw _ (b.raw_pivot i)).2.1
    | some j => exact b.shown.order i g j
  have h : b.a.Small i := not_not.mp g
  rw [ite_eq_left ((b.on_slot α β i y).mpr h),b.small_card α β h]
  change Vault.grade (b.a.vault α β) _ = _
  have t : Vault.off (b.a.vault α β) (b.slot α β i y).val = y.val + 1 :=
    b.off_slot α β i y
  rw [Vault.grade,t,ite_eq_right (Nat.succ_ne_zero _),b.costs α β h,b.a.d.read_card]
  rw [labels,dite_eq_right g]

end Hybrid
end NR15.Tier.Market
