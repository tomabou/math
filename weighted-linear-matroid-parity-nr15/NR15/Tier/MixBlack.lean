import NR15.Tier.MixRoute
/-! Each block of dark axes has rank bounded by the original black
dimension. A simple disjoint packing suffices even before proving
equality of the two colour counts. -/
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


theorem on_exists {k : Fin b.n} (h : b.on α β k = true) :
    ∃ (i : b.J) (y : b.Y α β i), b.slot α β i y = k ∧ b.a.Small i := by
  by_cases e : b.a.d.R.ofAxis k ∈ others b.a.d.R b.a.d.f
  · obtain ⟨⟨i,y⟩,rfl⟩ := (b.a.d.codes α β k).mpr e
    exact ⟨i,y,rfl,(b.on_slot α β i y).mp h⟩
  exact (Bool.eq_false_iff.mp (b.off_unit α β k e) h).elim

theorem on_shade {k : Fin b.n} (h : b.on α β k = true) :
    b.shade α β k = b.a.d.ink α β k := by
  obtain ⟨i,y,rfl,u⟩ := b.on_exists α β h
  exact b.shade_slot α β u y

theorem black_bound : b.black α β ≤ 2*Digit.height b.a.d.x := by
  let u := Digit.height b.a.d.x
  choose k m e _ using fun j : Fin (b.black α β) =>
    b.reads α β j.val (j.isLt.trans_le (b.room α β))
  have inj : Function.Injective k := fun i j t =>
    Fin.ext (((e i).symm.trans (congrArg (b.loc α β) t)).trans (e j))
  have w (i) : b.shade α β (k i) = true :=
    (b.numbered α β (k i) (m i)).2.2.mp ((e i).trans_lt i.isLt)
  have upper (i) (h : b.on α β (k i) = true) : b.a.d.loc α β (k i) < u :=
    ((b.a.d.numbered α β (k i) (m i)).2.2.mpr
      ((b.on_shade α β h).symm.trans (w i))).trans_le (b.a.d.shallow α β)
  have lower (i) (h : b.on α β (k i) ≠ true) : (k i).val < u :=
    (b.a.d.black_iff _).mp ((b.off_shade α β (k i) h).symm.trans (w i))
  let f : Fin (b.black α β) → Fin u ⊕ Fin u := fun i =>
    if h : b.on α β (k i) then .inl ⟨_,upper i h⟩ else .inr ⟨_,lower i h⟩
  have v : Function.Injective f := by
    intro i j t
    apply inj
    dsimp only [f] at t
    split_ifs at t <;> simp only [Sum.inl.injEq,Sum.inr.injEq,Fin.mk.injEq] at t
    · exact (b.a.d.mapped α β).injOn (m i) (m j) t
    exact Fin.ext t
  simpa only [Fintype.card_sum,Fintype.card_fin,two_mul,u] using Fintype.card_le_of_injective f v

end Hybrid
end NR15.Tier.Market

