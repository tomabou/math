import NR15.Flag.WarmChoice
import NR15.Flag.CapeBacks
import NR15.Flag.SailChoice
/-! The common portion of the two paths starts at position zero.
It has the same dimensions and number of stages in both frames. -/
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

variable {z' : Slot y} (v : Lift p₀ p₁ u σ q z)


def rechoose (W : Mem ℕ) (t : Mem ℕ) (M : Mem ℕ) (L : Mem ℕ) (i : ℕ) :=
  if W i = 0 then L i else M (t (W i-1))
variable (e₀ : Complete p₀) (e₁ : Complete p₁)
    {t₀ t₁ : Mem ℕ}
    {pick : Slot x → Fin n}
    (g₁ : Ordered.Growing m y 0)
    (focus : ∀ i : Slot x, t₀ i.val = (pick i).val)
    (worth : ∀ i : Slot x, Ordered.Bottom.Worth p₀ i (pick i))
    (use : ∀ i : Slot y, ∃ j, Ordered.Bottom.Worth p₁ i j ∧ t₁ i.val = j.val)
local notation "shift₀" => (rechoose (Prod.fst (create x y u)) t₀ (Prod.fst u) t₁)
include g₀ a e₀ e₁ focus worth

theorem Lift.new_choice (v : Lift p₀ p₁ u σ q z) :
    shift₀ z.val = (σ (pick q)).val := by
  obtain ⟨i,l,_⟩ := (worth q).1
  rw [rechoose,(reverse p₀ p₁ g₀ a e₀ e₁).mpr v,
    ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, focus]
  exact a.names _ (v.survives p₀ p₁ g₀ a (shrink p₀ q (mem_filter.mp (child_here l)).1))

include g₁ use
theorem next_selection :
    ∃ choice : Slot y → Fin m, (∀ i, Ordered.Bottom.Worth p₁ i (choice i)) ∧
      (∀ i, shift₀ i.val = (choice i).val) ∧
      ∀ j i, Lift p₀ p₁ u σ j i → choice i = σ (pick j) := by
  have good (i : Slot y) : ∃ j, Ordered.Bottom.Worth p₁ i j ∧ shift₀ i.val = j.val := by
    by_cases h : resides p₀ p₁ u σ i
    · obtain ⟨r,k⟩ := h
      exact ⟨_,k.chosen p₀ p₁ g₀ a g₁ (worth r),
        k.new_choice p₀ p₁ g₀ a e₀ e₁ focus worth⟩
    rw [rechoose,ite_eq_left ((absent p₀ p₁ g₀ a e₀ e₁).mpr h)]
    exact use i
  choose c h d using good
  exact ⟨c,h,d,fun j i v => Fin.ext ((d i).symm.trans (v.new_choice p₀ p₁ g₀ a e₀ e₁ focus worth))⟩

end NR15.Flag.Aux.Ridge
