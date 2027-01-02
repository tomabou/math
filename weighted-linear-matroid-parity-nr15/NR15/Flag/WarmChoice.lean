import NR15.Flag.WarmPins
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

namespace Lift
include v g₀ a



theorem holds (g : Ordered.Growing m y 0) (w : i ∈ NR15.Tier.Fold.Cell p₀ q j) :
    σ i ∈ NR15.Tier.Fold.Cell p₁ z (σ j) := by
  obtain ⟨e,t⟩ := mem_filter.mp w
  have h : σ i ∈ NR15.Tier.Fold.Core p₁ z := by
    rw [← v.core p₀ p₁ g₀ a]
    exact mem_image_of_mem _ e
  refine mem_filter.mpr ⟨h,?_,(v.ends p₀ p₁ g₀ a).children i e j t.2⟩
  have k := in_core.mp (bottom p₁ z)
  exact (Level.step ((Level.layers p₁.own p₁.order _).tree _ ⟨_,k⟩) k
    (g _ (Nat.zero_le _) _ (wide (depth p₁ z) le_rfl))).1 _ (in_core.mp h)

theorem chosen (g : Ordered.Growing m y 0) (w : Ordered.Bottom.Worth p₀ q j) :
    Ordered.Bottom.Worth p₁ z (σ j) := by
  obtain ⟨⟨i,l,h,e⟩,p⟩ := w
  have m := shrink p₀ q (mem_filter.mp l).1
  have b := shrink p₀ q (mem_filter.mp (child_here l)).1
  refine ⟨⟨σ i,v.holds p₀ p₁ g₀ a g l,fun k => h (v.inj p₀ p₁ g₀ a m b k),?_⟩,?_⟩
  · rw [v.pin];exact fun k => e (v.inj p₀ p₁ g₀ a m (home p₀ q) k)
  intro z' t
  obtain ⟨r,k,l'⟩ := v.child_back p₀ p₁ g₀ a t.1
  rw [l'.pin,p r ⟨k,?_⟩]
  rw [lev,lev,← v.width p₀ p₁ g₀ a,← l'.width p₀ p₁ g₀ a]
  exact t.2

end Lift
end NR15.Flag.Aux.Ridge
