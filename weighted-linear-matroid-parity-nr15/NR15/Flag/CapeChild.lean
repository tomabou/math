import NR15.Flag.CapeMap
/-! The children of a transported slot correspond bijectively
even at the first level after its lower endpoint. -/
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

theorem child_kept (l : Child p₀ q r) : kept p₀ u r := by
  have m := l.2 (home p₀ r)
  have w := in_core.mp m
  have t := wide (p:=p₀) (depth p₀ q) le_rfl
  refine ⟨by rw [l.1];omega,?_⟩
  rw [l.1,Nat.add_sub_cancel]
  exact ⟨vicinity p₀ w t,by
    rw [spot_eq p₀ w]
    exact (v.mark p₀ p₁ g₀ a (depth p₀ q) le_rfl).2⟩

theorem child (l : Child p₀ q r) (w : Lift p₀ p₁ u σ r z') : Child p₁ z z' := by
  have t : bot q + Level.extent y (σ (hub p₀ r)).val =
      bot z + Level.extent x (hub p₀ r).val :=
    (v.ends p₀ p₁ g₀ a).depth _ (l.2 (home p₀ r))
  constructor
  · have k := w.start.2
    rw [l.1] at k
    omega
  rw [← v.core p₀ p₁ g₀ a,← w.body p₀ p₁ g₀ a]
  exact image_subset_image l.2

theorem child_back (l : Child p₁ z z') :
    ∃ r, Child p₀ q r ∧ Lift p₀ p₁ u σ r z' := by
  have w := l.2 (home p₁ z')
  rw [← v.core p₀ p₁ g₀ a] at w
  obtain ⟨i,w,t⟩ := mem_image.mp w
  have h : bot q + Level.extent y (σ i).val = bot z + Level.extent x i.val :=
    (v.ends p₀ p₁ g₀ a).depth _ w
  rw [t] at h
  have k := belongs p₁ le_rfl (depth p₁ z')
  rw [l.1] at k
  have b : bot q + 1 < Level.extent x i.val := by omega
  have M := members p₀ b
  obtain ⟨r,e,f,_⟩ := child_exists w (Set.mem_toFinset.mp M.1) M.2
  obtain ⟨s,S⟩ := relocate p₀ p₁ g₀ a (v.child_kept p₀ p₁ g₀ a e)
  have y := v.child p₀ p₁ g₀ a e S
  have m : σ i ∈ Body p₁ s := by rw [← S.body p₀ p₁ g₀ a];exact mem_image_of_mem _ f
  rw [t] at m
  exact ⟨r,e,(y.unique l m (home _ _)) ▸ S⟩

theorem lower (l : line p₀ q r) (w : Lift p₀ p₁ u σ r z') : line p₁ z z' := by
  exact ⟨v.child p₀ p₁ g₀ a l.1 w,
    (v.level p₀ p₁ g₀ a).trans (l.2.trans (w.level p₀ p₁ g₀ a).symm)⟩

theorem lower_back (l : line p₁ z z') :
    ∃ r, line p₀ q r ∧ Lift p₀ p₁ u σ r z' := by
  obtain ⟨r,e,w⟩ := v.child_back p₀ p₁ g₀ a l.1
  exact ⟨r,⟨e,(v.level p₀ p₁ g₀ a).symm.trans (l.2.trans (w.level p₀ p₁ g₀ a))⟩,w⟩

end Lift
end NR15.Flag.Aux.Ridge

