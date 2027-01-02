import NR15.Flag.CoastMeter
/-! Costs remaining after an operation are compared in the
direction from new certificates back to old ones. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands Finset NR15.Run
open NR53.Front (Cabinet)
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}

variable {y : Cabinet F} {p' : Level.Sound m y} {z : Slot y}
    {σ : Fin n → Fin m} {u : Log} {Z : Set (Fin n)}
    {e g : ℕ}
    (p₀ : Level.Sound n x) (p₁ : Level.Sound m y)
    (g₀ : Ordered.Growing n x 0)
    (a : Retained x y u σ Z)

namespace Meter
variable {X : Meter p₀} {Y : Meter p₁}

structure Matches (X : Meter p₀) (Y : Meter p₁) (u : Log) (σ : Fin n → Fin m) : Prop where
  duration : ∀ q z, root p₀ q → root p₁ z → paired p₀ p₁ u σ q z →
    X.time q (cut p₀ u q) = Y.time z (base p₀ p₁ u σ z)
  common : ∀ q z, root p₀ q → root p₁ z → paired p₀ p₁ u σ q z →
    Debt.Map (Y.rule z) (X.rule q) 0 0 (X.time q (cut p₀ u q))

variable (t : Matches p₀ p₁ X Y u σ)
include p₀ p₁ a g₀
include t in
theorem first_le (q₀ : root p₀ q) (z₀ : root p₁ z) (b : paired p₀ p₁ u σ q z) :
    X.first N R h (cut p₀ u) q ≤ Y.first N R h (base p₀ p₁ u σ) z := by
  simp only [first,costs,(X.regular q).start,(Y.regular z).start,Nat.sub_zero,
    ← t.duration _ _ q₀ z₀ b,← same_load p₀ p₁ g₀ a b]
  exact (t.common _ _ q₀ z₀ b).le _ _

def active (p : Level.Sound n x) (b : Slot x → ℕ) := (roots p).filter fun q => 0 < b q

omit p₀ p₁ a g₀ in
theorem restricting (X : Meter p) (b : Slot x → ℕ) :
    X.retained N R h b = ∑ q ∈ active p b, X.first N R h b q := by
  exact (sum_subset (filter_subset _ _) (fun q w t =>
    X.zero b (Nat.eq_zero_of_not_pos (fun y => t (mem_filter.mpr ⟨w,y⟩))))).symm

include t
theorem remaining (N R h : ℕ) :
    X.retained N R h (cut p₀ u) ≤ Y.retained N R h (base p₀ p₁ u σ) := by
  let s := active p₀ (cut p₀ u)
  have f (q) (v : q ∈ s) := from_cut p₀ p₁ g₀ a (mem_filter.mp v).2
  let W (q) (v : q ∈ s) := (f q v).choose
  have k (q) (v : q ∈ s) : root p₁ (W q v) ∧ paired p₀ p₁ u σ q (W q v) :=
    (f q v).choose_spec
  rw [restricting]
  refine le_trans (b:=∑ i ∈ s.attach, Y.first N R h (base p₀ p₁ u σ) (W i.val i.prop)) ?_ ?_
  · rw [← sum_attach s (X.first N R h (cut p₀ u))]
    exact sum_le_sum fun i _ => first_le p₀ p₁ g₀ a t
      (root_iff.mp (mem_filter.mp i.prop).1) (k _ i.prop).1 (k _ i.prop).2
  let j := fun i : ↥s => W i.val i.prop
  have inj : Function.Injective j := by
    intro i l e
    have v := (k _ i.prop).2
    change W i.val i.prop = W l.val l.prop at e
    rw [e] at v
    exact Subtype.ext (paired_other p₀ p₁ g₀ a (root_iff.mp (mem_filter.mp i.prop).1)
      (root_iff.mp (mem_filter.mp l.prop).1) v (k _ l.prop).2)
  rw [← sum_image (f:=Y.first N R h (base p₀ p₁ u σ)) inj.injOn]
  apply sum_le_sum_of_subset
  intro i e
  obtain ⟨v,_,rfl⟩ := mem_image.mp e
  exact root_iff.mpr (k _ v.prop).1

end Meter
end NR15.Flag.Aux.Ridge

