import NR15.Tier.MixAction
/-! Evaluate any functional on a requested column. On the dark
pass it suffices to know the functional on physical dark inputs. -/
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

variable {R D : ℕ} {dark : Bool} {G : Grid F}


theorem evaluate {n : ℕ} (f : (Fin n → F) →ₗ[F] F) (g : Mem F) (x : Fin n → F)
    (h : ∀ k : Fin n, x k ≠ 0 → g k.val = f (axis F k)) :
    (∑ k : Fin n, g k.val * x k) = f x := by
  conv => rhs; rw [← Hubs.columns x,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]
  by_cases e : x i = 0
  · rw [e,zero_mul,zero_mul]
  rw [h i e]

theorem acted_on {i : b.J} (h : b.a.Small i) (y : b.Y α β i)
    (p : dark = true → b.shade α β (b.slot α β i y) = true)
    {j : ℕ} (t : j < D) :
    Passage.entry (b.pass α β R D dark G) j (b.slot α β i y).val =
      ∑ k : Fin b.n, G j k.val * b.a.d.v α β i y k := by
  let a := b.pass α β R D dark G
  let v := b.slot α β i y
  change (if b.on α β (b.slot α β i y) then
    if Blend.grade (b.blend α β) (b.slot α β i y).val = 0
    then G j (Blend.owner (b.blend α β) (b.slot α β i y).val)
    else (Passage.product a (Blend.owner (b.blend α β) (b.slot α β i y).val)).2 j
      ((Passage.product a (Blend.owner (b.blend α β) (b.slot α β i y).val)).1
        (Blend.offset (b.blend α β) (b.slot α β i y).val-1))
    else G j v.val) = _
  rw [ite_eq_left ((b.on_slot α β i y).mpr h),b.grade_slot,b.owner_slot,b.off_slot,
    Nat.add_sub_cancel]
  split
  next e =>
    rw [b.a.d.empty_vector α β i y ((b.small_zero α β h y).mp e)]
    simp [axis,Pi.single_apply,key]
  next ne =>
    have u : key i < Passage.n a := (pivot i).isLt
    rw [Passage.product,tab_in _ _ u]
    exact b.actual α β h y p ne t

theorem applied {k : Fin b.n} (p : dark = true → b.shade α β k = true)
    {j : ℕ} (t : j < D) (f : (Fin b.n → F) →ₗ[F] F)
    (q : ∀ l : Fin b.n, (dark = true → l.val < Digit.height b.a.d.x) →
      G j l.val = f (b.raw l)) :
    Passage.entry (b.pass α β R D dark G) j k.val = f (b.updated α β k) := by
  by_cases v : b.on α β k = true
  · obtain ⟨i,y,rfl,h⟩ := b.on_exists α β v
    rw [b.acted_on α β h y p t,b.updated_small α β h]
    apply evaluate
    intro l w
    have e : b.a.d.R.ofAxis l = i.val :=
      not_ne_iff.mp fun m => w (b.a.d.lift_zero α β i y l m)
    have d (z : dark = true) : l.val < Digit.height b.a.d.x := by
      have a := (b.on_shade α β v).symm.trans (p z)
      by_contra m
      apply w
      exact (congrFun (b.a.d.is_slot α β i y) l).symm.trans
        (b.a.d.white_zero α β _ a l m)
    exact (q l d).trans (congrArg f (b.shown.raw l (b.raw_small h l e)).1)
  rw [updated,ite_eq_right v]
  refine (ite_eq_right v).trans (q k ?_)
  intro e
  exact (b.a.d.black_iff _).mp ((b.off_shade α β k v).symm.trans (p e))

end Hybrid
end NR15.Tier.Market
